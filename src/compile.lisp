;;;; compile.lisp --- Pony methods to Lisp, compiled natively by SBCL.
;;;;
;;;; A method is compiled the first time it is called, for the types it
;;;; is called with (as ponyc reifies generics): CX turns a node into a
;;;; Lisp form and that form's static type, and SBCL's COMPILE does the
;;;; rest.  A call whose receiver's class is known is a call of that
;;;; method (or its body, if small); any other goes through the
;;;; receiver's descriptor.

(in-package :cl-shanks)

;;; Method instances

(defstruct (mi (:print-function (lambda (m s d) (declare (ignore d)) (write-string (mi-name m) s))))
  "A method of a type, with its type arguments."
  nom mn owner targs tenv mod ptypes ret partial name native
  (fn #'identity :type function)       ; what to call: compiles itself, at first
  (code nil))                          ; a behaviour's body, or an actor constructor's

(defun mi-kind (mi) (mn-kind (mi-mn mi)))
(defun nom-kind (nom) (ent-kind (nom-ent nom)))
(defun nom-num (x) (and (nom-p x) (ent-num (nom-ent x))))

(defvar *natives* (make-hash-table :test 'equal) "(CLASS . METHOD) to a function making a form.")
(defmacro defnative (class methods (&rest args) &body body)
  "METHODS of the standard library's CLASS as a Lisp form.  The arguments
are variables or constants; MI is the method instance."
  `(let ((f (lambda (mi ,@args)
              (declare (ignorable mi ,@(remove '&optional (ldiff args (member '&aux args)))))
              ,@body)))
     (dolist (m ',(if (listp methods) methods (list methods)))
       (setf (gethash (cons ,class m) *natives*) f))))

(defun find-native (nom mn owner)
  (let ((pkg (mod-pkg (ent-mod (nom-ent owner)))))
    (and (pkg-loaded pkg)              ; one of the standard library's
         (let ((m (symbol-name (mn-name mn))))
           (or (gethash (cons (symbol-name (ent-name (nom-ent nom))) m) *natives*)
               (gethash (cons (symbol-name (ent-name (nom-ent owner))) m) *natives*)
               (and (nom-num nom) (not (member (nom-num nom) '(:ptr :bool)))
                    (gethash (cons "number" m) *natives*)))))))

(defun get-mi (nom cand targs)
  "The instance of the method CAND, (MN . OWNER), for the receiver type NOM."
  (destructuring-bind (mn . owner) cand
    (let* ((targs (if (mn-tparams mn)
                      (targ-list (mn-tparams mn) targs (ent-mod (nom-ent owner)) (env-of owner))
                      nil)))
      (or (loop for m in (nom-minsts nom)
                when (and (eq (mi-mn m) mn) (equal (mi-targs m) targs)) return m)
          (let* ((mod (ent-mod (nom-ent owner)))
                 (tenv (if (mn-tparams mn) (bind-targs (mn-tparams mn) targs mod (env-of owner)) (env-of owner)))
                 (mi (make-mi :nom nom :mn mn :owner owner :targs targs :tenv tenv :mod mod
                              :partial (mn-partial mn)
                              :name (format nil "~a.~a~@[[~{~a~^, ~}]~]" (tyname nom) (mn-name mn)
                                            (mapcar #'tyname targs)))))
            (let ((*mod* mod) (*tenv* tenv))
              (setf (mi-ptypes mi) (mapcar (lambda (p) (rt (second p))) (mn-params mn))
                    (mi-ret mi) (cond ((eq (mn-kind mn) :new) nom)
                                      ((eq (mn-kind mn) :be) (bt "None"))
                                      ((mn-ret mn) (rt (mn-ret mn)))
                                      (t (bt "None")))))
            (setf (mi-native mi) (find-native nom mn owner)
                  (mi-fn mi) (cond ((eq (mn-kind mn) :be) (sender mi))
                                   ((and (eq (mn-kind mn) :new) (eq (nom-kind nom) :actor)) (spawner mi))
                                   (t (stub mi))))
            (push mi (nom-minsts nom))
            mi)))))

(defun stub (mi) (lambda (&rest args) (compile-mi mi) (apply (mi-fn mi) args)))
(defun sender (mi)
  (setf (mi-code mi) (lambda (&rest args) (compile-mi mi) (apply (the function (mi-code mi)) args)))
  (lambda (&rest args) (enqueue-mi mi args)))
(defun enqueue-mi (mi args) (enqueue (lambda (&rest args) (apply (the function (mi-code mi)) args)) args))
(defun spawner (mi)
  (setf (mi-code mi) (lambda (&rest args) (compile-mi mi) (apply (the function (mi-code mi)) args)))
  (let ((desc (desc-for (mi-nom mi))) (n (length (field-table (mi-nom mi)))))
    (lambda (&rest args)
      (let ((o (make-array (1+ n) :initial-element 0)))
        (setf (svref o 0) desc)
        (enqueue-mi mi (cons o args))
        o))))

;;; What is being compiled

(defstruct (var (:constructor make-var (form type))) form type)
(defvar *env* nil "Locals in scope: an alist from name to VAR.")
(defvar *self* nil "The receiver, a variable.")
(defvar *self-nom* nil)
(defvar *mi* nil)
(defvar *ret-block* nil)
(defvar *ret-ty* nil)
(defvar *ret-used* nil)
(defvar *raise* nil "A function giving the form that raises an error here.")
(defvar *loop* nil)
(defvar *cleanups* nil "Functions giving what to run on the way out: then clauses, disposals.")
(defvar *hoists* nil "A cell of the variables (SYM REP) the enclosing sequence must bind.")
(defvar *inlining* nil)
(defvar *line* nil)

(defun raise-form () (funcall *raise*))

(defun rep (x) (cond ((nom-p x) (or (ent-num (nom-ent x)) :dyn)) (t :dyn)))
(defun raw-p (rep) (not (member rep '(:dyn :bool :ptr))))

(defun conv (form from to)
  "FORM, of type FROM, as a value of type TO."
  (cond ((or (eq from to) (never-p from) (never-p to)) form)
        (t (let ((a (rep from)) (b (rep to)))
             (cond ((and (raw-p a) (raw-p b)) (if (eq a b) form (convert-number form a b)))
                   ((raw-p a) (box-form form a))
                   ((raw-p b) (unbox-form form b))
                   (t form))))))

(defun immutable-p (form)
  (or (and (symbolp form) (not (get form 'mut))) (numberp form) (characterp form)
      (and (consp form) (eq (car form) 'quote))))

(defun call-with-forms (forms fn)
  "Bind FORMS in order, and call FN with variables (or constants) for them."
  (let* ((bindings nil)
         (vars (mapcar (lambda (f) (if (immutable-p f) f
                                       (let ((g (gensym "T"))) (push (list g f) bindings) g)))
                       forms))
         (body (apply fn vars)))
    (cond ((null bindings) body)
          ((and (null (cdr bindings)) (eq body (caar bindings))) (cadar bindings))
          (t `(let* ,(nreverse bindings) ,body)))))
(defmacro with-forms (vars forms &body body)
  `(call-with-forms (list ,@forms) (lambda ,vars ,@body)))

(defun prim-const (nom)
  "The one value of a primitive."
  (let ((d (desc-for nom))) `',(or (desc-const d) (setf (desc-const d) (vector d)))))
(defun none-form () (prim-const (bt "None")))
(defun prim-value (nom) (second (prim-const nom)))

(defun dummy (rep) (case rep (:f64 0d0) (:f32 0f0) (t 0)))
(defun type-decl (sym rep) (if (raw-p rep) `((declare (type ,(rep-type rep) ,sym))) nil))

(defun hoist (type name)
  "A variable for NAME bound by the enclosing sequence, unset."
  (let ((g (gensym (symbol-name name))))
    (setf (get g 'mut) t)
    (push (list g (rep type)) (car *hoists*))
    (push (cons name (make-var g type)) *env*)
    g))

(defun with-hoists (fn)
  "FN's form, with the variables it hoisted bound around it."
  (let* ((*hoists* (list nil)) (form (funcall fn)))
    (if (car *hoists*)
        `(let ,(loop for (g r) in (car *hoists*) collect (list g (dummy r)))
           (declare (ignorable ,@(mapcar #'first (car *hoists*))))
           ,@(loop for (g r) in (car *hoists*) append (type-decl g r))
           ,form)
        form)))

;;; Expressions

(defmacro defcx (tags (n e) &body body)
  "How to compile a node: N the node, E the type its context wants (nil if
it says nothing, :void if the value isn't used).  Gives a form and its type."
  `(let ((f (lambda (,n ,e) (declare (ignorable ,n ,e))
              (block ,(let ((tag (if (listp tags) (car tags) tags)))
                        (intern (format nil "CX-~a" (subseq (symbol-name tag) 3)) :cl-shanks))
                ,@body))))
     (dolist (tag ',(if (listp tags) tags (list tags))) (setf (get tag 'cx) f))))

(defun cx (n e)
  (let ((f (get (pn-id n) 'cx)))
    (unless f (cfail "can't compile ~a" (pn-id n)))
    (let ((*line* (pn-line n)))
      (handler-bind ((pony-compile-error
                       (lambda (c) (unless (err-line* c)
                                     (setf (err-line* c) *line* (err-file c) (mod-file *mod*))))))
        (funcall (the function f) n e)))))

(defun want (e) (if (eq e :void) nil e))
(defun cx-as (n type)
  "N's form, as a value of TYPE."
  (multiple-value-bind (f ty) (cx n type) (conv f ty type)))
(defun cx-void (n) (values (cx n :void)))

(defun single (n)
  "What a sequence of one expression holds."
  (loop while (and (eq (pn-id n) 'tk_seq) (null (cdr (pn-kids n)))) do (setf n (kid n 0)))
  n)

(defcx tk_seq (n e)
  (let ((ty nil))
    (let ((form (let ((*env* *env*)) (with-hoists (lambda () (multiple-value-bind (f x) (cx-stmts (pn-kids n) e) (setf ty x) f))))))
      (values form ty))))

(defun let-node-p (n) (member (pn-id n) '(tk_let tk_var tk_embed)))
(defun dontcare-p (n) (and (eq (pn-id n) 'tk_reference) (eq (pn-value (kid n 0)) (id "_"))))

(defun local-binding (lhs rhs k)
  "let NAME: TYPE = RHS, around the form K makes."
  (let* ((name (pn-value (kid lhs 0))) (tn (opt (kid lhs 1))) (g (gensym (symbol-name name))))
    (multiple-value-bind (f ty)
        (if tn (let ((ty (rt tn))) (values (cx-as rhs ty) ty)) (cx rhs nil))
      (when (never-p ty) (return-from local-binding f))
      (bind-local g name ty f (not (eq (pn-id lhs) 'tk_let)) k))))

(defun bind-local (g name ty form mutable k)
  (if (and (not mutable) (immutable-p form))
      (progn (push (cons name (make-var form ty)) *env*) (funcall k))
      (progn
        (when mutable (setf (get g 'mut) t))
        (push (cons name (make-var g ty)) *env*)
        `(let ((,g ,form)) (declare (ignorable ,g)) ,@(type-decl g (rep ty)) ,(funcall k)))))

(defun cx-stmts (stmts e)
  (setf stmts (remove 'tk_semi stmts :key #'pn-id))
  (let ((s (first stmts)) (more (rest stmts)) (ty nil))
    (flet ((rest-form () (multiple-value-bind (f x) (cx-stmts more e) (setf ty x) f)))
      (cond
        ((null s) (values (none-form) (bt "None")))
        ((null more) (cx s e))
        ;; let x = ...: a binding around the rest.
        ((and (eq (pn-id s) 'tk_assign) (let-node-p (kid s 0)))
         (let ((f (let ((*line* (pn-line s))) (local-binding (kid s 0) (kid s 1) #'rest-form))))
           (values f (or ty +never+))))
        ((and (let-node-p s) (opt (kid s 1)))
         (let* ((x (rt (kid s 1))) (name (pn-value (kid s 0))))
           (values (bind-local (gensym (symbol-name name)) name x (dummy (rep x)) t #'rest-form) ty)))
        ;; (let a, let b) = ...
        ((and (eq (pn-id s) 'tk_assign) (eq (pn-id (single (kid s 0))) 'tk_tuple)
              (every (lambda (x) (let ((x (single x))) (or (let-node-p x) (dontcare-p x)))) (pn-kids (single (kid s 0)))))
         (multiple-value-bind (f x) (cx (kid s 1) nil)
           (if (never-p x) (values f x)
               (let ((lhs (mapcar #'single (pn-kids (single (kid s 0))))))
                 (values
                  (with-forms (v) (f)
                    (labels ((go-on (ls i)
                               (cond ((null ls) (rest-form))
                                     ((dontcare-p (car ls)) (go-on (cdr ls) (1+ i)))
                                     (t (multiple-value-bind (ef et) (tuple-elem v x i (length lhs))
                                          (let* ((l (car ls)) (name (pn-value (kid l 0)))
                                                 (want (if (opt (kid l 1)) (rt (kid l 1)) et)))
                                            (bind-local (gensym (symbol-name name)) name want (conv ef et want)
                                                        (eq (pn-id l) 'tk_var)
                                                        (lambda () (go-on (cdr ls) (1+ i))))))))))
                      (go-on lhs 0)))
                  (or ty +never+))))))
        (t (multiple-value-bind (f x) (cx s :void)
             (if (never-p x) (values f x)
                 (let ((r (rest-form)))
                   (values (if (and (consp r) (eq (car r) 'progn)) `(progn ,f ,@(cdr r)) `(progn ,f ,r))
                           ty)))))))))

(defun tuple-elem (v type i n)
  "Element I of the tuple V, of N elements, and its type."
  (let* ((tups (remove-if-not (lambda (x) (and (tup-p x) (= n (length (tup-elems x))))) (members-of type)))
         (et (union-of (mapcar (lambda (x) (nth i (tup-elems x))) tups))))
    (when (null tups) (cfail "not a tuple of ~d: ~a" n (tyname type)))
    (values (unbox-form `(svref (truly-the simple-vector ,v) ,(1+ i)) (rep et)) et)))

(defcx (tk_recover) (n e) (cx (kid n 1) e))
(defcx (tk_consume) (n e) (cx (kid n 1) e))
(defcx tk_true (n e) (values t (bt "Bool")))
(defcx tk_false (n e) (values nil (bt "Bool")))
(defcx tk_this (n e) (this-value))
(defcx tk_semi (n e) (values nil (bt "None")))

(defun this-value ()
  (let ((c (assoc (id "this") (field-table *self-nom*))))
    (if c (field-ref *self* c) (values *self* *self-nom*))))

;;; Literals

(defun number-expected (e floating)
  "The number type a literal takes where E is wanted."
  (let* ((ms (remove-if-not (lambda (x) (and (nom-num x) (not (member (nom-num x) '(:bool :ptr)))))
                            (and (ty-p e) (loop for x in (members-of e) append (if (isec-p x) (isec-members x) (list x))))))
         (fs (remove-if-not (lambda (x) (float-kind-p (nom-num x))) ms)))
    (cond ((and floating fs) (first fs))
          (floating (bt "F64"))
          ((null ms) (bt "I64"))
          ((null (cdr ms)) (first ms))
          ((member (bt "I64") ms) (bt "I64"))
          (t (or (find-if-not (lambda (x) (float-kind-p (nom-num x))) ms) (first ms))))))

(defun number-value (v kind)
  (case kind
    (:f64 (float-of v 1d0)) (:f32 (float-of v 1f0))
    (t (wrap-number (if (integerp v) v (truncate v)) kind))))
(defun float-of (v one)
  (handler-case (float v one)
    (error () (if (> (abs v) 1)
                  (if (typep one 'double-float) sb-ext:double-float-positive-infinity sb-ext:single-float-positive-infinity)
                  (float 0 one)))))
(defun wrap-number (v kind)
  (if (num-sign kind) (sb-c::mask-signed-field (num-bits kind) v) (ldb (byte (num-bits kind) 0) v)))

(defun number-literal (v e)
  (let ((ty (number-expected e (not (integerp v)))))
    (values (number-value v (nom-num ty)) ty)))
(defcx tk_int (n e) (number-literal (pn-value n) e))
(defcx tk_float (n e)
  (let ((ty (number-expected e t))) (values (number-value (pn-value n) (nom-num ty)) ty)))
(defcx tk_string (n e) (values `',(string-literal (pn-value n)) (bt "String")))

(defun literal-p (n)
  "Is N a number with no type of its own?"
  (case (pn-id n)
    ((tk_int tk_float) t)
    (tk_seq (and (null (cdr (pn-kids n))) (literal-p (kid n 0))))
    ((tk_unary_minus tk_unary_minus_tilde) (literal-p (kid n 0)))
    ((tk_plus tk_minus tk_multiply tk_divide tk_rem tk_mod tk_lshift tk_rshift tk_and tk_or tk_xor)
     (and (literal-p (kid n 0)) (literal-p (kid n 1))))
    (tk_not (literal-p (kid n 0)))
    (tk_if (and (literal-p (car (last (pn-kids (kid n 1))))) (opt (kid n 2)) (literal-p (kid n 2))))))

(defcx tk_tuple (n e)
  (let* ((kids (pn-kids n)) (k (length kids))
         (wants (let ((ts (remove-if-not (lambda (x) (and (tup-p x) (= k (length (tup-elems x)))))
                                         (and (ty-p e) (members-of e)))))
                  (cond ((null ts) (make-list k))
                        ((null (cdr ts)) (tup-elems (car ts)))
                        (t (loop for i below k collect (union-of (mapcar (lambda (x) (nth i (tup-elems x))) ts)))))))
         (forms nil) (types nil))
    (loop for x in kids for w in wants
          do (multiple-value-bind (f ty) (cx x w)
               (when (never-p ty) (return-from cx-tuple (values `(progn ,@(reverse forms) ,f) ty)))
               (let ((w* (if (and w (not (raw-p (rep w))) (raw-p (rep ty)) nil) w ty)))
                 (push (conv f ty (if (raw-p (rep w*)) (bt "Any") w*)) forms) (push ty types))))
    (values `(vector +tup+ ,@(nreverse forms)) (tuple-of (nreverse types)))))

(defun array-element-wanted (e)
  "What an array literal's elements should be where E is wanted."
  (dolist (x (and (ty-p e) (loop for x in (members-of e) append (if (isec-p x) (isec-members x) (list x)))))
    (when (and (nom-p x) (nom-args x) (null (cdr (nom-args x)))
               (or (eq (nom-ent x) (builtin-ent "Array")) (eq (nom-kind x) :interface) (eq (nom-kind x) :trait)))
      (return (first (nom-args x))))))

(defun array-form (nom elems)
  "An Array NOM of the values the forms ELEMS give."
  (let* ((kind (rep (first (nom-args nom)))) (n (length elems)) (d (desc-for nom)))
    (if (eq kind :u8)
        (let ((alloc (max 32 (pow2-ceiling n))))
          (if (every #'integerp elems)
              `(vector ',d ,n ,alloc
                       (copy-seq (the octets ',(replace (make-octets alloc) elems))))
              `(let ((v (make-octets ,alloc)))
                 ,@(loop for x in elems for i from 0 collect `(setf (aref v ,i) ,x))
                 (vector ',d ,n ,alloc v))))
        (if (and (> n 16) (every #'immutable-p elems) (notany #'symbolp elems))
            `(vector ',d ,n ,n (copy-seq (the simple-vector ',(map 'vector (lambda (x) (if (consp x) (second x) x)) elems))))
            `(vector ',d ,n ,n (vector ,@elems))))))

(defcx tk_array (n e)
  (let* ((elems (remove 'tk_semi (opt-kids (kid n 1)) :key #'pn-id))
         (want (if (opt (kid n 0)) (rt (kid n 0)) (array-element-wanted e)))
         (forms nil))
    (unless want
      (let ((ts nil))
        (dolist (x elems) (unless (literal-p x) (let ((*env* *env*) (*hoists* (list nil))) (push (nth-value 1 (cx x nil)) ts))))
        (setf want (if ts (union-of ts) (bt "I64")))))
    (dolist (x elems) (push (cx-as x want) forms))
    (let ((nom (nominal (builtin-ent "Array") (list want))))
      (values (if forms (array-form nom (nreverse forms)) `(vector ',(desc-for nom) 0 0 0)) nom))))

(defcx tk_location (n e)
  (cx-type-call (bt "_SourceLoc") (id "create") nil
                (list (cons `',(string-literal (bytes (mod-file *mod*))) (bt "String"))
                      (cons `',(string-literal (bytes (symbol-name (ent-name (nom-ent *self-nom*))))) (bt "String"))
                      (cons `',(string-literal (bytes (symbol-name (mn-name (mi-mn *mi*))))) (bt "String"))
                      (cons (pn-line n) (bt "USize")) (cons 1 (bt "USize")))
                nil e))

;;; Names, fields, types used as values

(defun type-name-p (name)
  (let ((c (find-if #'alpha-char-p (symbol-name name)))) (and c (upper-case-p c))))

(defun type-expr (n)
  "The type N names, if it names one."
  (case (pn-id n)
    (tk_reference
     (let ((name (pn-value (kid n 0))))
       (and (type-name-p name)
            (or (cdr (assoc name *tenv*))
                (let ((ent (lookup-type name)))
                  (if ent (instantiate ent nil) (cfail "can't find declaration of '~a'" name)))))))
    (tk_qualify
     (let ((x (kid n 0)) (args (pn-kids (kid n 1))))
       (cond ((and (eq (pn-id x) 'tk_reference) (type-name-p (pn-value (kid x 0))))
              (instantiate (or (lookup-type (pn-value (kid x 0)))
                               (cfail "can't find declaration of '~a'" (pn-value (kid x 0))))
                           (mapcar #'rt args)))
             ((alias-type x) (instantiate (alias-type x) (mapcar #'rt args))))))
    (tk_dot (let ((ent (alias-type n))) (and ent (instantiate ent nil))))
    (tk_seq (and (null (cdr (pn-kids n))) (type-expr (kid n 0))))))

(defun alias-type (n)
  "The entity of pkg.Type, where pkg is a package's alias."
  (and (eq (pn-id n) 'tk_dot) (eq (pn-id (kid n 0)) 'tk_reference)
       (let ((name (pn-value (kid (kid n 0) 0))))
         (and (not (assoc name *env*))
              (let ((p (cdr (assoc name (mod-aliases *mod*)))))
                (and p (gethash (pn-value (kid n 1)) (pkg-types p))))))))

(defun field-ref (obj f)
  "The field F, (NAME INDEX TYPE FLD), of OBJ."
  (let ((r (rep (third f))))
    (values (let ((x `(svref (truly-the simple-vector ,obj) ,(second f))))
              (if (raw-p r) `(truly-the ,(rep-type r) ,x) x))
            (third f))))

(defun self-field (name) (assoc name (field-table *self-nom*)))

(defcx tk_reference (n e)
  (let* ((name (pn-value (kid n 0))) (v (cdr (assoc name *env*))))
    (cond (v (values (var-form v) (var-type v)))
          ((self-field name) (field-ref *self* (self-field name)))
          ((type-expr n) (type-value (type-expr n) e))
          (t (cfail "can't find declaration of '~a'" name)))))

(defun type-value (ty e)
  "A type used as a value: its create()."
  (if (and (nom-p ty) (eq (nom-kind ty) :primitive) (null (nom-num ty)))
      (values (prim-const ty) ty)
      (cx-type-call ty (id "create") nil nil nil e)))

(defcx tk_qualify (n e)
  (let ((ty (type-expr n))) (if ty (type-value ty e) (cfail "type arguments on a value"))))

(defcx tk_dot (n e)
  (let ((ty (type-expr n)) (name (pn-value (kid n 1))))
    (if ty (type-value ty e)
        (multiple-value-bind (f x) (cx (kid n 0) nil)
          (let ((elem (tuple-index name)))
            (cond ((never-p x) (values f x))
                  (elem (multiple-value-bind (ef et)
                            (tuple-elem f x elem (length (tup-elems (find-if #'tup-p (members-of x)))))
                          (values ef et)))
                  (t (cx-field f x name))))))))

(defun tuple-index (name)
  (let ((s (symbol-name name)))
    (and (> (length s) 1) (char= (char s 0) #\_) (every #'digit-char-p (subseq s 1))
         (1- (parse-integer s :start 1)))))

(defun cx-field (f x name)
  (let ((nom (find-if (lambda (m) (and (nom-p m) (assoc name (field-table m))))
                      (if (isec-p x) (isec-members x) (members-of x)))))
    (unless nom (cfail "couldn't find '~a' in '~a'" name (tyname x)))
    (field-ref f (assoc name (field-table nom)))))

;;; Assignment

(defun store (place-form value void type)
  "Set PLACE-FORM to VALUE, giving what it held."
  (if void
      (values `(setf ,place-form ,value) (bt "None"))
      (values (with-forms (v) (value) `(prog1 ,(raw-read place-form type) (setf ,place-form ,v))) type)))
(defun raw-read (place type)
  (let ((r (rep type))) (if (raw-p r) `(truly-the ,(rep-type r) ,place) place)))

(defcx tk_assign (n e)
  (let* ((lhs (single (kid n 0))) (rhs (kid n 1)) (void (eq e :void)))
    (flet ((place (type fn)
             (let ((v (cx-as rhs type))) (funcall fn v))))
      (case (pn-id lhs)
        ((tk_let tk_var tk_embed)
         (multiple-value-bind (f ty) (if (opt (kid lhs 1)) (let ((ty (rt (kid lhs 1)))) (values (cx-as rhs ty) ty)) (cx rhs nil))
           (let ((g (hoist ty (pn-value (kid lhs 0)))))
             (if void (values `(setq ,g ,f) (bt "None")) (values `(setq ,g ,f) ty)))))
        (tk_reference
         (let* ((name (pn-value (kid lhs 0))) (v (cdr (assoc name *env*))))
           (cond (v (place (var-type v) (lambda (x) (store-var (var-form v) x void (var-type v)))))
                 ((self-field name) (cx-set-field *self* (self-field name) rhs void))
                 ((eq name (id "_")) (cx rhs :void))
                 (t (cfail "can't find declaration of '~a'" name)))))
        (tk_dot
         (let ((name (pn-value (kid lhs 1))))
           (if (eq (pn-id (kid lhs 0)) 'tk_this)
               (multiple-value-bind (s ty) (this-value)
                 (cx-set-field s (or (assoc name (field-table ty)) (cfail "couldn't find '~a' in '~a'" name (tyname ty))) rhs void))
               ;; The right side first, then the object.
               (multiple-value-bind (of ot) (cx (kid lhs 0) nil)
                 (let* ((fld (or (loop for m in (members-of ot) thereis (and (nom-p m) (assoc name (field-table m))))
                                 (cfail "couldn't find '~a' in '~a'" name (tyname ot))))
                        (v (cx-as rhs (third fld))))
                   (let ((ty nil))
                     (values (with-forms (v o) (v of)
                               (multiple-value-bind (f x)
                                   (store `(svref (truly-the simple-vector ,o) ,(second fld)) v void (third fld))
                                 (setf ty x) f))
                             ty)))))))
        (tk_call
         ;; x(i) = v is x.update(i, v).
         (destructuring-bind (callee pos named q) (pn-kids lhs)
           (cx-call (if (type-expr callee) (cfail "can't assign to a type")
                        (make-pn 'tk_dot nil (pn-line lhs) (list callee (make-pn 'tk_id (id "update") (pn-line lhs)))))
                    (append (opt-kids pos) (list rhs)) (opt-kids named) (opt q) e)))
        (tk_tuple
         (multiple-value-bind (f x) (cx rhs nil)
           (if (never-p x) (values f x)
               (let ((ls (mapcar #'single (pn-kids lhs))) (olds nil) (oldts nil))
                 (values
                  (with-forms (v) (f)
                    (let ((sets (loop for l in ls for i from 0
                                      unless (dontcare-p l)
                                        collect (multiple-value-bind (ef et) (tuple-elem v x i (length ls))
                                                  (multiple-value-bind (sf st) (assign-value l ef et void)
                                                    (if void sf
                                                        (let ((g (gensym "OLD")))
                                                          (push (conv g st (bt "Any")) olds) (push st oldts)
                                                          `(setq ,g ,sf))))))))
                      (if void `(progn ,@sets nil)
                          `(let ,(loop for s in sets collect (second s)) ,@sets (vector +tup+ ,@(reverse olds))))))
                  (if void (bt "None") (tuple-of (reverse oldts))))))))
        (t (cfail "can't assign to this"))))))

(defun store-var (g x void type)
  (if void (values `(setq ,g ,x) (bt "None"))
      (values (with-forms (v) (x) `(prog1 ,g (setq ,g ,v))) type)))

(defun cx-set-field (obj fld rhs void)
  (store `(svref (truly-the simple-vector ,obj) ,(second fld)) (cx-as rhs (third fld)) void (third fld)))

(defun assign-value (lhs form ty void)
  "Assign FORM, of type TY, to the left side LHS (of a tuple)."
  (case (pn-id lhs)
    ((tk_let tk_var)
     (let* ((want (if (opt (kid lhs 1)) (rt (kid lhs 1)) ty)) (g (hoist want (pn-value (kid lhs 0)))))
       (values `(setq ,g ,(conv form ty want)) want)))
    (t (let ((name (gensym "V")))
         ;; Through a variable, as any other assignment.
         (push (cons name (make-var form ty)) *env*)
         (cx (make-pn 'tk_assign nil (pn-line lhs)
                      (list lhs (make-pn 'tk_reference nil (pn-line lhs) (list (make-pn 'tk_id name (pn-line lhs))))))
             (if void :void nil))))))

;;; Arithmetic

(defparameter *ops*
  '((tk_plus :+ "add") (tk_minus :- "sub") (tk_multiply :* "mul") (tk_divide :/ "div") (tk_rem :% "rem")
    (tk_mod :%% "mod") (tk_plus_tilde :+ "add_unsafe") (tk_minus_tilde :- "sub_unsafe")
    (tk_multiply_tilde :* "mul_unsafe") (tk_divide_tilde :/ "div_unsafe") (tk_rem_tilde :% "rem_unsafe")
    (tk_mod_tilde :%% "mod_unsafe") (tk_lshift :<< "shl") (tk_rshift :>> "shr")
    (tk_lshift_tilde :<< "shl_unsafe") (tk_rshift_tilde :>> "shr_unsafe")
    (tk_eq := "eq") (tk_ne :/= "ne") (tk_lt :< "lt") (tk_le :<= "le") (tk_gt :> "gt") (tk_ge :>= "ge")
    (tk_eq_tilde := "eq_unsafe") (tk_ne_tilde :/= "ne_unsafe") (tk_lt_tilde :< "lt_unsafe")
    (tk_le_tilde :<= "le_unsafe") (tk_gt_tilde :> "gt_unsafe") (tk_ge_tilde :>= "ge_unsafe")
    (tk_and :and "op_and") (tk_or :or "op_or") (tk_xor :xor "op_xor")))
(defparameter *comparisons* '(:= :/= :< :<= :> :>=))

(defun wrap-form (form kind)
  (if (integerp form) (wrap-number form kind)
      (let ((bits (num-bits kind)))
        (if (num-sign kind) `(sb-c::mask-signed-field ,bits ,form) `(logand ,form ,(1- (ash 1 bits)))))))

(defun shift-count (b bits)
  (if (integerp b) (min b (1- bits)) `(truly-the (integer 0 ,(1- bits)) (min ,b ,(1- bits)))))

(defun arith (op kind a b)
  "The operator OP on two numbers of KIND: variables or constants."
  (let ((floating (float-kind-p kind)) (bits (num-bits kind)))
    (cond
      ((eq kind :bool) (ecase op (:= `(eq ,a ,b)) ((:/= :xor) `(not (eq ,a ,b))) (:and `(if ,a ,b nil)) (:or `(if ,a t ,b))))
      ;; An ordered comparison (LLVM's ONE): false if either is a NaN.
      ((and floating (eq op :/=)) `(or (< ,a ,b) (> ,a ,b)))
      ((eq op :/=) `(not (= ,a ,b)))
      ((member op *comparisons*) (list (ecase op (:= '=) (:< '<) (:<= '<=) (:> '>) (:>= '>=)) a b))
      (floating
       (ecase op (:+ `(+ ,a ,b)) (:- `(- ,a ,b)) (:* `(* ,a ,b)) (:/ `(/ ,a ,b))
         (:% `(,(if (eq kind :f64) 'f64-rem 'f32-rem) ,a ,b))
         (:%% `(,(if (eq kind :f64) 'f64-mod 'f32-mod) ,a ,b))))
      (t (ecase op
           ((:+ :- :*) (wrap-form (list (ecase op (:+ '+) (:- '-) (:* '*)) a b) kind))
           (:/ (cond ((eql b 0) 0)
                     ((integerp b) (wrap-form `(values (truncate ,a ,b)) kind))
                     (t `(if (eql ,b 0) 0 ,(if (num-sign kind) (wrap-form `(values (truncate ,a ,b)) kind)
                                              `(values (truncate ,a ,b)))))))
           (:% (cond ((eql b 0) 0) ((integerp b) `(rem ,a ,b)) (t `(if (eql ,b 0) 0 (rem ,a ,b)))))
           (:%% (cond ((eql b 0) 0) ((integerp b) `(mod ,a ,b)) (t `(if (eql ,b 0) 0 (mod ,a ,b)))))
           ;; The count is clamped to the width less one, as gen_shl and gen_shr do.
           (:<< (wrap-form `(ash ,a ,(shift-count b bits)) kind))
           (:>> `(ash ,a ,(let ((c (shift-count b bits))) (if (integerp c) (- c) `(- ,c)))))
           (:and `(logand ,a ,b)) (:or `(logior ,a ,b)) (:xor `(logxor ,a ,b)))))))

(defun f64-rem (a b) (if (or (zerop b) (/= a a) (/= b b) (> (abs a) most-positive-double-float)) (sb-kernel:make-double-float -524288 0)
                         (if (> (abs b) most-positive-double-float) a (rem a b))))
(defun f32-rem (a b) (coerce (f64-rem (coerce a 'double-float) (coerce b 'double-float)) 'single-float))
(defun f64-mod (a b) (let ((r (f64-rem a b))) (if (and (/= r 0) (/= (signum r) (signum b)) (= r r)) (+ r b) r)))
(defun f32-mod (a b) (coerce (f64-mod (coerce a 'double-float) (coerce b 'double-float)) 'single-float))

(defun f2i (x lo hi)
  "A float to an integer, as Pony's: saturating, and 0 for a NaN."
  (cond ((/= x x) 0) ((>= x hi) hi) ((<= x lo) lo) (t (values (truncate x)))))

(defun convert-number (form from to)
  (cond
    ((eq from to) form)
    ((and (float-kind-p from) (float-kind-p to)) `(coerce ,form ',(rep-type to)))
    ((float-kind-p to) (if (integerp form) (number-value form to) `(coerce ,form ',(rep-type to))))
    ((float-kind-p from)
     (let ((bits (num-bits to)))
       `(truly-the ,(rep-type to)
                   ,(if (num-sign to) `(f2i ,form ,(- (ash 1 (1- bits))) ,(1- (ash 1 (1- bits)))) `(f2i ,form 0 ,(1- (ash 1 bits)))))))
    ((or (and (eq (num-sign from) (num-sign to)) (<= (num-bits from) (num-bits to)))
         (and (not (num-sign from)) (num-sign to) (< (num-bits from) (num-bits to))))
     form)
    (t (wrap-form form to))))

(defun partial-arith (op kind a b)
  "+? and the like: an error if the result doesn't fit."
  (let* ((bits (num-bits kind)) (sign (num-sign kind))
         (lo (if sign (- (ash 1 (1- bits))) 0)) (hi (if sign (1- (ash 1 (1- bits))) (1- (ash 1 bits)))))
    (flet ((check (form) (let ((g (gensym "R"))) `(let ((,g ,form)) (if (and (<= ,lo ,g) (<= ,g ,hi)) (truly-the ,(rep-type kind) ,g) ,(raise-form))))))
      (ecase op
        (:+ (check `(+ ,a ,b))) (:- (check `(- ,a ,b))) (:* (check `(* ,a ,b)))
        ((:/ :% :%%) `(if (eql ,b 0) ,(raise-form)
                          ,(check (list (ecase op (:/ 'truncate) (:% 'rem) (:%% 'mod)) a b))))))))

(defun shift-type (ty)
  "The type of a shift's count: a signed number's unsigned one."
  (let ((u (cdr (assoc (nom-num ty) '((:i8 . :u8) (:i16 . :u16) (:i32 . :u32) (:i64 . :u64) (:i128 . :u128)
                                      (:isize . :usize) (:ilong . :ulong))))))
    (if u (kind-type u) ty)))

(defun number-type-p (ty) (let ((k (nom-num ty))) (and k (not (eq k :ptr)))))

(defun cx-binop (n e)
  (destructuring-bind (tk op method) (assoc (pn-id n) *ops*)
    (declare (ignore tk))
    (let* ((ln (kid n 0)) (rn (kid n 1)) (q (opt (kid n 2))) (hint (if (member op *comparisons*) nil (want e)))
           (shift (member op '(:<< :>>))))
      (multiple-value-bind (lf lt rf rtype)
          (cond ((and (literal-p ln) (not (literal-p rn)) (not shift))
                 (multiple-value-bind (rf rtype) (cx rn nil)
                   (multiple-value-bind (lf lt) (cx ln rtype) (values lf lt rf rtype))))
                (t (multiple-value-bind (lf lt) (cx ln (if (literal-p ln) hint nil))
                     (cond ((never-p lt) (return-from cx-binop (values lf lt)))
                           ((not (number-type-p lt)) (values lf lt nil nil))
                           ;; Bool's and, or don't evaluate their right side unless they need it.
                           ((and (eq (nom-num lt) :bool) (member op '(:and :or)))
                            (multiple-value-bind (rf rt*) (let ((*env* *env*)) (cx rn (bt "Bool")))
                              (declare (ignore rt*))
                              (return-from cx-binop
                                (values (if (eq op :and) `(if ,lf ,rf nil) `(if ,lf t ,rf)) (bt "Bool")))))
                           (t (multiple-value-bind (rf rtype) (cx rn (if shift (shift-type lt) lt))
                                (values lf lt rf rtype)))))))
        (cond
          ((and rtype (never-p rtype)) (values `(progn ,lf ,rf) rtype))
          ((null rtype)
           (cx-method-call lf lt (mkid (if q (concatenate 'string method "_partial") method)) nil (list rn) nil e))
          ((and (number-type-p lt) (number-type-p rtype) (or shift (eq (nom-num lt) (nom-num rtype))))
           (let ((kind (nom-num lt)))
             ;; A count is taken as unsigned.
             (when (and shift (num-sign (nom-num rtype)))
               (setf rf (if (integerp rf) (ldb (byte (num-bits (nom-num rtype)) 0) rf)
                            `(logand ,rf ,(1- (ash 1 (num-bits (nom-num rtype))))))))
             (values (with-forms (a b) (lf rf)
                       (cond (q (partial-arith op kind a b))
                             ((and (integerp a) (integerp b) (not (member op *comparisons*)) (not (eq kind :bool)))
                              (eval (arith op kind a b)))
                             (t (arith op kind a b))))
                     (if (or (member op *comparisons*) (eq kind :bool)) (bt "Bool") lt))))
          (t (cfail "operator ~(~a~) on ~a and ~a" op (tyname lt) (tyname rtype))))))))

(dolist (o *ops*) (setf (get (first o) 'cx) #'cx-binop))

(defcx tk_not (n e)
  (multiple-value-bind (f ty) (cx (kid n 0) (want e))
    (case (nom-num ty)
      ((nil) (if (never-p ty) (values f ty) (cx-method-call f ty (id "op_not") nil nil nil e)))
      (:bool (values `(not ,f) ty))
      (t (values (wrap-form `(lognot ,f) (nom-num ty)) ty)))))

(defcx (tk_unary_minus tk_unary_minus_tilde) (n e)
  (let ((x (single (kid n 0))))
    (case (pn-id x)
      (tk_int (number-literal (- (pn-value x)) e))
      (tk_float (let ((ty (number-expected e t))) (values (number-value (- (pn-value x)) (nom-num ty)) ty)))
      (t (multiple-value-bind (f ty) (cx (kid n 0) (want e))
           (cond ((not (number-type-p ty)) (cx-method-call f ty (id "neg") nil nil nil e))
                 ((float-kind-p (nom-num ty)) (values `(- ,f) ty))
                 (t (values (wrap-form `(- ,f) (nom-num ty)) ty))))))))

(defun cx-is (n)
  (multiple-value-bind (af at) (cx (kid n 0) nil)
    (multiple-value-bind (bf bt*) (cx (kid n 1) (if (number-type-p at) at nil))
      (let ((a (rep at)) (b (rep bt*)))
        (cond ((and (raw-p a) (raw-p b)) (if (eq a b) `(= ,af ,bf) (with-forms (x y) (af bf) `(progn ,x ,y nil))))
              ((or (eq a :ptr) (eq b :ptr)) `(ptr-eq ,af ,bf))
              ((or (object-type-p at) (object-type-p bt*)) `(eq ,(conv af at (bt "Any")) ,(conv bf bt* (bt "Any"))))
              (t `(same ,(conv af at (bt "Any")) ,(conv bf bt* (bt "Any")))))))))
(defcx tk_is (n e) (values (cx-is n) (bt "Bool")))
(defcx tk_isnt (n e) (values `(not ,(cx-is n)) (bt "Bool")))

(defun object-type-p (ty)
  "Is every value of TY an object (compared by EQ, with a descriptor in it)?"
  (cond ((uni-p ty) (every #'object-type-p (uni-members ty)))
        ((nom-p ty) (and (null (nom-num ty)) (concrete-p ty)))))
(defun vector-type-p (ty)
  "Is every value of TY a vector, with a descriptor first?"
  (cond ((uni-p ty) (every #'vector-type-p (uni-members ty)))
        ((tup-p ty) t)
        ((nom-p ty) (and (concrete-p ty) (not (member (nom-num ty) '(:usize :u8 :f64 :f32 :bool :ptr)))))))

(defcx tk_digestof (n e)
  (multiple-value-bind (f ty) (cx (kid n 0) nil)
    (values (let ((k (rep ty)))
              (cond ((and (raw-p k) (not (float-kind-p k)) (<= (num-bits k) 64)) `(ldb (byte ,(num-bits k) 0) ,f))
                    ((eq k :ptr) `(ptr-address ,f))
                    (t `(truly-the (unsigned-byte 64) (digest ,(conv f ty (bt "Any")))))))
            (bt "USize"))))
(defcx tk_address (n e) (cfail "addressof isn't supported"))

;;; Calls

(defcx tk_call (n e)
  (destructuring-bind (callee pos named q) (pn-kids n)
    (cx-call callee (opt-kids pos) (opt-kids named) (opt q) e)))

(defun cx-call (callee pos named q e)
  (declare (ignore q))
  (let ((targs nil) (whole callee))
    (when (and (eq (pn-id callee) 'tk_qualify) (not (type-expr callee)))
      (setf targs (mapcar #'rt (pn-kids (kid callee 1))) callee (kid callee 0)))
    (let ((ty (type-expr whole)))
      (cond
        (ty
         ;; Type(args): create(args), or create()(args) if create takes nothing.
         (let ((c (and (nom-p ty) (first (find-method* ty (id "create"))))))
           (if (and (nom-p ty) (find-method* ty (id "apply")) (or (null c) (null (mn-params (car c)))))
               (multiple-value-bind (f x) (type-value ty nil)
                 (cx-method-call f x (id "apply") nil pos named e))
               (cx-type-call ty (id "create") nil pos named e))))
        ((eq (pn-id callee) 'tk_dot)
         (let ((lhs (kid callee 0)) (name (pn-value (kid callee 1))))
           (let ((ty (type-expr lhs)))
             (if ty (cx-type-call ty name targs pos named e)
                 (multiple-value-bind (f x) (cx lhs nil)
                   (cond ((never-p x) (values f x))
                         ;; A field holding something to apply.
                         ((or (tuple-index name)
                              (and (nom-p x) (assoc name (field-table x)) (null (find-method* x name))))
                          (multiple-value-bind (ff ft) (cx callee nil)
                            (cx-method-call ff ft (id "apply") targs pos named e)))
                         (t (cx-method-call f x name targs pos named e))))))))
        ((eq (pn-id callee) 'tk_chain)
         (multiple-value-bind (f x) (cx (kid callee 0) nil)
           (if (never-p x) (values f x)
               (values (with-forms (v) (f)
                         `(progn ,(cx-method-call v x (pn-value (kid callee 1)) targs pos named :void) ,v))
                       x))))
        ((eq (pn-id callee) 'tk_tilde) (cx-partial (kid callee 0) (pn-value (kid callee 1)) targs pos named))
        ((and (eq (pn-id callee) 'tk_reference)
              (let ((name (pn-value (kid callee 0))))
                (and (not (assoc name *env*)) (not (self-field name)))))
         ;; foo(args): this.foo(args).
         (cx-method-call *self* *self-nom* (pn-value (kid callee 0)) targs pos named e))
        (t (multiple-value-bind (f x) (cx callee nil)
             (if (never-p x) (values f x)
                 (cx-method-call f x (id "apply") targs pos named e))))))))

(defun find-call (ty name targs)
  "The method NAME of the type TY, as (MN . OWNER), and the type that has it."
  (dolist (m (if (isec-p ty) (isec-members ty) (members-of ty))
             (cfail "couldn't find '~a' in '~a'" name (tyname ty)))
    (cond ((nom-p m)
           (let ((c (find-method* m name))) (when c (return (values (pick-method c targs) m)))))
          ((isec-p m)
           (dolist (x (isec-members m))
             (let ((c (and (nom-p x) (find-method* x name))))
               (when c (return-from find-call (values (pick-method c targs) x)))))))))

(defun cx-args (mi pos named)
  "The forms for the parameters of MI, in order.  Arguments are nodes, or
(FORM . TYPE)."
  (let* ((mn (mi-mn mi)) (params (mn-params mn)) (ptypes (mi-ptypes mi)) (forms (make-list (length params) :initial-element nil))
         (given (make-list (length params) :initial-element nil)))
    (when (> (length pos) (length params)) (cfail "too many arguments"))
    (flet ((arg (a ty) (if (pn-p a) (cx-as a ty) (conv (car a) (cdr a) ty))))
      (loop for a in pos for ty in ptypes for i from 0
            do (setf (nth i forms) (arg a ty) (nth i given) t))
      (dolist (a named)
        (let ((i (or (position (pn-value (kid a 0)) params :key #'first)
                     (cfail "no parameter called ~a" (pn-value (kid a 0))))))
          (setf (nth i forms) (cx-as (kid a 1) (nth i ptypes)) (nth i given) t)))
      (loop for p in params for ty in ptypes for i from 0
            unless (nth i given)
              do (let ((d (third p)))
                   (unless d (cfail "not enough arguments"))
                   (setf (nth i forms)
                         (if (eq (pn-id (single d)) 'tk_location) (cx-as (single d) ty)
                             (let ((*env* nil) (*mod* (mi-mod mi)) (*tenv* (mi-tenv mi)) (*self-nom* (mi-nom mi)))
                               (cx-as d ty)))))))
    forms))

(defun has-method (ty name)
  (some (lambda (m) (and (nom-p m) (find-method* m name))) (if (isec-p ty) (isec-members ty) (members-of ty))))

(defun cx-method-call (rf ty name targs pos named e)
  "RF.NAME(POS, NAMED), RF of type TY."
  (when (and (eq name (id "ne")) (not (has-method ty name)) (has-method ty (id "eq")))
    (return-from cx-method-call (values `(not ,(cx-method-call rf ty (id "eq") targs pos named e)) (bt "Bool"))))
  (multiple-value-bind (cand nom) (find-call ty name targs)
    (cond
      ((eq (mn-kind (car cand)) :new)
       ;; A constructor called on a value makes another of its type.
       (cx-type-call nom name targs pos named e))
      ((and (concrete-p ty) (or (eq ty nom)))
       (let* ((mi (get-mi nom cand targs)) (args (cx-args mi pos named)))
         (values (call-in-order rf args (lambda (r &rest as) (emit-call mi r as (eq e :void))))
                 (mi-ret mi))))
      (t (cx-virtual rf ty nom cand targs pos named)))))

(defun call-in-order (rf args fn)
  "Pony evaluates a call's arguments before its receiver."
  (if (immutable-p rf)
      (call-with-forms args (lambda (&rest as) (apply fn rf as)))
      (call-with-forms (append args (list rf))
                       (lambda (&rest as) (apply fn (car (last as)) (butlast as))))))

(defun checked (form partial ret)
  "A call's result: raising its error, and saying its type."
  (let ((r (rep ret)))
    (cond (partial (let ((g (gensym "R")))
                     `(let ((,g ,form)) (if (eq ,g (+err+)) ,(raise-form)
                                            ,(if (raw-p r) `(truly-the ,(rep-type r) ,g) g)))))
          ((raw-p r) `(truly-the ,(rep-type r) (values ,form)))
          (t form))))

(defun emit-call (mi self args void)
  "Call MI: SELF and ARGS are variables or constants."
  (cond
    ((and (mi-native mi) (native-form mi self args)))
    ((inlinable-p mi) (inline-call mi self args void))
    (t (checked `(funcall (mi-fn ',mi) ,@(if (eq (mi-kind mi) :new) nil (list self)) ,@args)
                (mi-partial mi) (mi-ret mi)))))

(defun native-form (mi self args)
  "MI's form from natives.lisp, unless that leaves it to its Pony source."
  (let ((f (apply (the function (mi-native mi)) mi self args)))
    (cond ((eq f :default) nil) ((null f) ''nil) (t f))))

(defun cx-type-call (ty name targs pos named e)
  "TY.NAME(POS, NAMED): a constructor, or a method of a new TY."
  (unless (nom-p ty) (cfail "can't call ~a on ~a" name (tyname ty)))
  (let ((cands (find-method* ty name)))
    (cond
      ((and (null cands) (eq name (id "create")))
       ;; The constructor nobody wrote.
       (when (or pos named) (cfail "~a has no create" (tyname ty)))
       (cond ((eq (nom-kind ty) :primitive) (values (prim-const ty) ty))
             (t (values (default-create ty) ty))))
      ((null cands) (cfail "couldn't find '~a' in '~a'" name (tyname ty)))
      (t (let ((cand (pick-method cands targs)))
           (if (eq (mn-kind (car cand)) :new)
               (let* ((mi (get-mi ty cand targs)) (args (cx-args mi pos named)))
                 (values (call-with-forms args (lambda (&rest as) (emit-call mi nil as (eq e :void)))) ty))
               (multiple-value-bind (f x) (if (number-type-p ty) (values (dummy (rep ty)) ty) (type-value ty nil))
                 (cx-method-call f x name targs pos named e))))))))

(defun default-create (nom)
  (let ((*self-nom* nom) (*env* nil) (*mod* (ent-mod (nom-ent nom))) (*tenv* (env-of nom)) (g (gensym "SELF")))
    `(let ((,g (vector ',(desc-for nom) ,@(mapcar (constantly 0) (field-table nom)))))
       ,@(field-inits nom g)
       ,g)))

(defun field-inits (nom self)
  (let ((*self* self))
    (loop for f in (field-table nom)
          when (fld-init (fourth f))
            collect `(setf (svref ,self ,(second f))
                           ,(with-hoists (lambda () (cx-as (fld-init (fourth f)) (third f))))))))

;;; Dispatch through a descriptor

(defvar *sel-table* (make-hash-table :test 'equal))
(defstruct sel index name targs ptypes ret partial nparams)

(defun get-sel (name targs ptypes ret)
  (let ((key (list* name (length ptypes) (rep ret) (append (mapcar #'rep ptypes) (mapcar #'ty-id targs)))))
    (or (gethash key *sel-table*)
        (let ((s (make-sel :name name :targs targs :ptypes ptypes :ret ret)))
          (setf (sel-index s) (new-slot (lambda (self &rest args) (apply (the function (resolve s self)) self args)))
                (gethash key *sel-table*) s)))))

(defun resolve (s self)
  "The function for the selector S on SELF's class: found, and put in its
descriptor."
  (let* ((d (desc-of self)) (nom (desc-ty d))
         (cand (and nom (pick-method (or (find-method* nom (sel-name s))
                                         (error "~a has no method ~a" d (sel-name s)))
                                     (sel-targs s))))
         (mi (get-mi nom cand (sel-targs s))))
    (setf (svref (desc-vt d) (sel-index s))
          (if (and (null (raw-reason s mi)) (not (mi-native mi)) (not (member (mi-kind mi) '(:new))))
              (progn (when (eq (mi-kind mi) :fun) (compile-mi mi)) (mi-fn mi))
              (adapter s mi)))))

(defun raw-reason (s mi)
  "Whether values change their representation between S's callers and MI."
  (or (raw-p (rep (mi-nom mi)))
      (some (lambda (a b) (and (not (eq (rep a) (rep b))) (or (raw-p (rep a)) (raw-p (rep b))))) (sel-ptypes s) (mi-ptypes mi))
      (and (not (eq (rep (sel-ret s)) (rep (mi-ret mi)))) (or (raw-p (rep (sel-ret s))) (raw-p (rep (mi-ret mi)))))))

(defun adapter (s mi)
  (let* ((ps (loop for nil in (sel-ptypes s) collect (gensym "P"))) (nom (mi-nom mi)))
    (compile-form
     `(lambda (self ,@ps)
        (declare (ignorable self ,@ps))
        ,@(loop for p in ps for ty in (sel-ptypes s) append (type-decl p (rep ty)))
        (block %fn
          ,(let ((*raise* (lambda () '(return-from %fn (+err+)))) (*inlining* nil) (*env* nil) (*mod* (mi-mod mi)) (*tenv* nil))
             (conv (with-forms (r) ((conv 'self (bt "Any") nom))
                     (call-with-forms
                      (loop for p in ps for a in (sel-ptypes s) for b in (mi-ptypes mi) collect (conv p a b))
                      (lambda (&rest as) (emit-call mi r as nil))))
                   (mi-ret mi) (sel-ret s))))))))

(defun cx-virtual (rf ty nom cand targs pos named)
  (let* ((mi (get-mi nom cand targs)) (args (cx-args mi pos named))
         (ret (if (uni-p ty)
                  (union-of (loop for m in (uni-members ty)
                                  collect (multiple-value-bind (c n) (find-call m (mn-name (car cand)) targs)
                                            (mi-ret (get-mi n c targs)))))
                  (mi-ret mi)))
         (partial (if (uni-p ty)
                      (some (lambda (m) (mn-partial (car (find-call m (mn-name (car cand)) targs)))) (uni-members ty))
                      (mi-partial mi)))
         (s (get-sel (mn-name (car cand)) (mi-targs mi) (mi-ptypes mi) ret)))
    (values (call-in-order rf args
                           (lambda (r &rest as)
                             (checked `(funcall (truly-the function
                                                           (svref (desc-vt ,(if (vector-type-p ty)
                                                                                `(truly-the desc (svref (truly-the simple-vector ,r) 0))
                                                                                `(desc-of ,r)))
                                                                  ,(sel-index s)))
                                                ,r ,@as)
                                      partial ret)))
            ret)))

;;; Type tests

(defvar *test-slots* (make-hash-table :test 'eq))
(defun test-slot (ty)
  (or (gethash ty *test-slots*) (setf (gethash ty *test-slots*) (new-slot 0))))

(defun desc-is (d ty slot)
  "Is the class with the descriptor D a subtype of TY?"
  (let ((r (and (desc-ty d) (sub (desc-ty d) ty))))
    (setf (svref (desc-vt d) slot) r)
    r))

(defun type-test (v from to)
  "A form: is V, a variable of type FROM, a TO?"
  (cond
    ((sub from to) t)
    ((raw-p (rep from)) (if (nom-p to) (sub from to) (and (uni-p to) (some (lambda (m) (sub from m)) (uni-members to)))))
    ((uni-p to) (let ((ts (remove nil (mapcar (lambda (m) (type-test v from m)) (uni-members to)))))
                  (cond ((member t ts) t) ((null ts) nil) (t `(or ,@ts)))))
    ((isec-p to) `(and ,@(mapcar (lambda (m) (type-test v from m)) (isec-members to))))
    ((tup-p to)
     (let ((n (length (tup-elems to))))
       `(and ,@(unless (tup-p from)
                 `((simple-vector-p ,v) (eq (svref ,v 0) +tup+)
                   ,@(unless (every (lambda (m) (or (not (tup-p m)) (= n (length (tup-elems m))))) (members-of from))
                       `((= (length (truly-the simple-vector ,v)) ,(1+ n))))))
             ,@(loop for x in (tup-elems to) for i from 0
                     collect (let* ((ft (if (some (lambda (m) (and (tup-p m) (= n (length (tup-elems m))))) (members-of from))
                                            (nth-value 1 (tuple-elem v from i n)) (bt "Any")))
                                    (g (gensym "E")))
                               ;; The element as stored: dyn.
                               (if (raw-p (rep ft)) (sub ft x)
                                   `(let ((,g (svref (truly-the simple-vector ,v) ,(1+ i)))) (declare (ignorable ,g))
                                      ,(type-test g ft x))))))))
    ((nom-p to)
     (let ((kind (nom-num to)) (possible (possible-members from to)))
       (cond
         ((null possible) nil)
         ((eq kind :usize) `(integerp ,v))
         ((eq kind :u8) `(characterp ,v))
         ((eq kind :bool) `(or (eq ,v t) (eq ,v nil)))
         ((eq kind :f64) `(typep ,v 'double-float))
         ((eq kind :f32) `(typep ,v 'single-float))
         ((concrete-p to)
          (let ((c (and (eq (nom-kind to) :primitive) (null kind) (prim-const to))))
            (cond (c `(eq ,v ,c))
                  ((vector-type-p from) `(eq (svref (truly-the simple-vector ,v) 0) ',(desc-for to)))
                  (t `(and (simple-vector-p ,v) (eq (svref (truly-the simple-vector ,v) 0) ',(desc-for to)))))))
         ;; A few classes: each is or isn't one.
         ((and (uni-p from) (every #'concrete-p (uni-members from)))
          (type-test v from (union-of (remove-if-not (lambda (m) (sub m to)) (uni-members from)))))
         (t (let ((slot (test-slot to)) (d (gensym "D")) (r (gensym "R")))
              `(let* ((,d (desc-of ,v)) (,r (svref (desc-vt ,d) ,slot)))
                 (if (eql ,r 0) (desc-is ,d ',to ,slot) ,r)))))))
    (t nil)))

(defun possible-members (from to)
  "The members of FROM that could be a TO."
  (remove-if-not (lambda (m) (or (not (concrete-p m)) (sub m to))) (members-of from)))

(defcx tk_as (n e)
  (multiple-value-bind (f from) (cx (kid n 0) nil)
    (let ((to (as-type (kid n 1) from)))
      (if (never-p from) (values f from)
          (values (with-forms (v) (f)
                    (let ((test (type-test v from to)))
                      (if (eq test t) (conv v from to) `(if ,test ,(conv v from to) ,(raise-form)))))
                  to)))))

(defun as-type (node from)
  "The type of `as NODE': an element written _ is whatever it is."
  (if (and (eq (pn-id node) 'tk_tupletype))
      (let* ((n (length (pn-kids node))))
        (tuple-of (loop for k in (pn-kids node) for i from 0
                        collect (if (or (eq (pn-id k) 'tk_dontcaretype)
                                        (and (eq (pn-id k) 'tk_nominal) (eq (pn-value (kid k 1)) (id "_"))))
                                    (nth-value 1 (tuple-elem 'v from i n))
                                    (rt k)))))
      (rt node)))

;;; Branches

(defstruct (br (:constructor make-br (cell type))) cell type)
(defun branch (n e)
  "Compile the branch N, in a scope of its own, to be converted by JOIN."
  (multiple-value-bind (f ty) (let ((*env* *env*)) (cx n e)) (make-br (list 'progn f) ty)))
(defun none-branch () (make-br (list 'progn (none-form)) (bt "None")))
(defun join (branches e)
  "Give BRANCHES one type, and say it."
  (cond ((eq e :void) (if (and branches (every (lambda (b) (never-p (br-type b))) branches)) +never+ (bt "None")))
        (t (let ((ty (if (and e (notevery (lambda (b) (never-p (br-type b))) branches)) e
                         (union-of (mapcar #'br-type branches)))))
             (dolist (b branches) (setf (second (br-cell b)) (conv (second (br-cell b)) (br-type b) ty)))
             ty))))

(defun branch-hint (nodes e)
  "If only some of the branches say what number they are, the others are that."
  (or e
      (and (some #'last-literal-p nodes)
           (dolist (n nodes)
             (unless (last-literal-p n)
               (let ((ty (let ((*env* *env*) (*hoists* (list nil))) (nth-value 1 (cx n nil)))))
                 (when (number-type-p ty) (return ty))))))))
(defun last-literal-p (n)
  (and n (if (eq (pn-id n) 'tk_seq) (literal-p (car (last (pn-kids n)))) (literal-p n))))

(defcx tk_if (n e)
  (destructuring-bind (c then else) (pn-kids n)
    (multiple-value-bind (cf ct) (cx c nil)
      (when (never-p ct) (return-from cx-if (values cf ct)))
      (let* ((e (branch-hint (if (opt else) (list then else) (list then)) e))
             (a (branch then e)) (b (if (opt else) (branch else e) (none-branch))) (ty (join (list a b) e)))
        (values (if (and (eq e :void) (none-p else)) `(when ,cf ,(br-cell a)) `(if ,cf ,(br-cell a) ,(br-cell b))) ty)))))

(defcx tk_ifdef (n e)
  (destructuring-bind (c then else &rest r) (pn-kids n)
    (declare (ignore r))
    (cond ((ifdef-holds c) (cx then e))
          ((opt else) (cx else e))
          (t (values (none-form) (bt "None"))))))

(defcx tk_iftype_set (n e)
  (destructuring-bind (clause else) (pn-kids n)
    (cond ((sub (rt (kid clause 0)) (rt (kid clause 1))) (cx (kid clause 2) e))
          ((opt else) (cx else e))
          (t (values (none-form) (bt "None"))))))

;;; Loops

(defstruct lp brk cont value branches cleanups brk-used cont-used e)

(defun loop-parts (body else e fn)
  "Compile BODY and ELSE of a loop; FN gets the body's form and gives the
loop's, with (break) to leave when its test fails."
  (let* ((void (and (eq e :void)))
         (l (make-lp :brk (gensym "BREAK") :cont (gensym "CONTINUE") :cleanups *cleanups* :e e))
         (b (let ((*loop* l)) (if (pn-p body) (branch body e) (funcall body e))))
         (else-b (if (opt else) (branch else e) (none-branch)))
         (ty (join (list* b else-b (lp-branches l)) e)))
    (when (never-p ty) (setf ty (bt "None")))
    (flet ((block-if (used name form) (if used `(block ,name ,form) form)))
      (values
       (if (and void (none-p else))
           `(block ,(lp-brk l)
              ,(funcall fn (block-if (lp-cont-used l) (lp-cont l) (br-cell b)) `(return-from ,(lp-brk l) nil)))
           `(let ((r nil) (ran nil))
              (declare (ignorable r))
              (block ,(lp-brk l)
                ,(funcall fn
                          `(progn (setq ran nil)
                                  ,(block-if t (lp-cont l) `(progn (setq r ,(br-cell b)) (setq ran t))))
                          `(return-from ,(lp-brk l) (if ran r ,(br-cell else-b)))))))
       ty))))
;; (A valued loop's result: `r' may hold a raw number, as the type says.)

(defun typed-loop (body else e fn)
  (multiple-value-bind (f ty) (loop-parts body else e fn)
    (values (if (raw-p (rep ty)) `(truly-the ,(rep-type (rep ty)) ,f) f) ty)))

(defcx tk_while (n e)
  (destructuring-bind (c body else) (pn-kids n)
    (let* ((*env* *env*) (cf (cx c nil)))
      (typed-loop body else e (lambda (b leave) `(loop (unless ,cf ,leave) ,b))))))

(defcx tk_repeat (n e)
  (destructuring-bind (body c else) (pn-kids n)
    (let ((cf (cx c nil)))
      (typed-loop body else e (lambda (b leave) `(loop ,b (when ,cf ,leave)))))))

(defun bind-ids (seq form ty k)
  "for's and with's names: bind SEQ to FORM around what K makes."
  (let ((x (single seq)))
    (if (eq (pn-id x) 'tk_tuple)
        (with-forms (v) (form)
          (labels ((next (kids i)
                     (if (null kids) (funcall k)
                         (multiple-value-bind (ef et) (tuple-elem v ty i (length (pn-kids x)))
                           (bind-ids (car kids) ef et (lambda () (next (cdr kids) (1+ i))))))))
            (next (pn-kids x) 0)))
        (let ((name (pn-value (kid x 0))))
          (if (eq name (id "_")) `(progn ,form ,(funcall k))
              (bind-local (gensym (symbol-name name)) name ty form nil k))))))

(defun loop-body (names value-fn body)
  "A for's body: its names bound to the next value, then BODY.  A function
for LOOP-PARTS."
  (lambda (e)
    (let* ((*env* *env*) (ty nil))
      (multiple-value-bind (vf vt) (funcall value-fn)
        (let ((f (with-hoists
                   (lambda ()
                     (bind-ids names vf vt
                               (lambda () (multiple-value-bind (f x) (cx body e) (setf ty x) f)))))))
          (make-br (list 'progn f) ty))))))

(defun loop-break () `(return-from ,(lp-brk *loop*) nil))

(defcx tk_for (n e)
  (destructuring-bind (names iter body else) (pn-kids n)
    (let* ((iter (single iter)) (c (and (eq (pn-id iter) 'tk_call) (none-p (kid iter 2)) (kid iter 0)))
           (dot (and c (eq (pn-id c) 'tk_dot) c)))
      (cond
        ;; Several iterators at once.
        ((eq (pn-id iter) 'tk_tuple)
         (let ((its (loop for k in (pn-kids iter) collect (multiple-value-list (cx k nil)))))
           (call-with-typed its (lambda (vars) (for-iterators vars t names body else e)))))
        ;; An Array's values: by index, as ArrayValues does.
        ((and dot (null (opt-kids (kid iter 1))) (eq (pn-value (kid dot 1)) (id "values"))
              (not (type-expr (kid dot 0))))
         (multiple-value-bind (f ty) (cx (kid dot 0) nil)
           (if (and (nom-p ty) (or (eq (nom-ent ty) (builtin-ent "Array")) (eq (nom-ent ty) (builtin-ent "String"))))
               (for-array f ty names body else e)
               (multiple-value-bind (f ty) (if (never-p ty) (values f ty) (cx-method-call f ty (id "values") nil nil nil nil))
                 (for-iterator f ty names body else e)))))
        ;; Range[USize].till(0, n).
        ((and dot (type-expr (kid dot 0)) (nom-p (type-expr (kid dot 0)))
              (eq (ent-name (nom-ent (type-expr (kid dot 0)))) (id "Range"))
              (member (nom-num (first (nom-args (type-expr (kid dot 0))))) '(:usize :u64 :u32))
              (member (pn-value (kid dot 1)) (list (id "till")))
              (= 2 (length (opt-kids (kid iter 1))))
              (let ((z (single (first (pn-kids (kid iter 1)))))) (and (eq (pn-id z) 'tk_int) (eql 0 (pn-value z)))))
         (let* ((ty (first (nom-args (type-expr (kid dot 0))))) (to (cx-as (second (pn-kids (kid iter 1))) ty))
                (i (gensym "I")) (g (gensym "TO")))
           (setf (get i 'mut) t)
           (let ((rty nil))
             (values `(let ((,g ,to) (,i 0)) ,@(type-decl g (rep ty)) ,@(type-decl i (rep ty))
                        ,(multiple-value-bind (f x)
                             (typed-loop (loop-body names (lambda () (values `(prog1 ,i (setq ,i (truly-the ,(rep-type (rep ty)) (1+ ,i)))) ty)) body)
                                         else e
                                         (lambda (b leave) `(loop (unless (< ,i ,g) ,leave) ,b)))
                           (setf rty x) f))
                     rty))))
        (t (multiple-value-bind (f ty) (cx iter nil) (for-iterator f ty names body else e)))))))

(defun call-with-typed (pairs fn)
  (let ((ty nil))
    (values (call-with-forms (mapcar #'first pairs)
                             (lambda (&rest vs)
                               (multiple-value-bind (f x) (funcall fn (loop for v in vs for p in pairs collect (list v (second p))))
                                 (setf ty x) f)))
            ty)))

(defun for-iterator (f ty names body else e)
  (if (never-p ty) (values f ty)
      (call-with-typed (list (list f ty)) (lambda (vars) (for-iterators vars nil names body else e)))))

(defun for-iterators (vars tuple names body else e)
  (let ((tests (loop for (v ty) in vars collect (cx-method-call v ty (id "has_next") nil nil nil nil))))
    (typed-loop
     (loop-body names
                (lambda ()
                  ;; An iterator that fails ends the loop.
                  (let* ((leave (loop-break)) (*raise* (lambda () leave)))
                    (if tuple
                        (let ((fs nil) (ts nil))
                          (loop for (v ty) in vars
                                do (multiple-value-bind (f x) (cx-method-call v ty (id "next") nil nil nil nil)
                                     (push (conv f x (if (raw-p (rep x)) (bt "Any") x)) fs) (push x ts)))
                          (values `(vector +tup+ ,@(nreverse fs)) (tuple-of (nreverse ts))))
                        (destructuring-bind ((v ty)) vars (cx-method-call v ty (id "next") nil nil nil nil)))))
                body)
     else e
     (lambda (b leave) `(loop (unless (and ,@tests) ,leave) ,b)))))

(defun for-array (f ty names body else e)
  (let* ((et (if (eq (nom-ent ty) (builtin-ent "String")) (bt "U8") (first (nom-args ty))))
         (i (gensym "I")) (rty nil))
    (setf (get i 'mut) t)
    (values
     (with-forms (a) (f)
       `(let ((,i 0))
          (declare (type index ,i))
          ,(multiple-value-bind (f x)
               (typed-loop
                (loop-body names
                           (lambda () (values (with-forms (p) (`(svref (truly-the simple-vector ,a) 3))
                                                `(prog1 ,(ptr-ref-form p i (rep et)) (setq ,i (truly-the index (1+ ,i))))) et))
                           body)
                else e
                (lambda (b leave) `(loop (unless (< ,i (str-size ,a)) ,leave) ,b)))
             (setf rty x) f)))
     rty)))

;;; Jumps

(defun run-cleanups (from to)
  (loop for c on from until (eq c to) collect (let ((*cleanups* (cdr c))) (funcall (car c)))))

(defun jump (forms) (values (if (cdr forms) `(progn ,@forms) (car forms)) +never+))

(defcx tk_return (n e)
  (setf *ret-used* t)
  (let ((v (opt (kid n 0))))
    (if (or (null v) (eq *ret-ty* :self))
        (jump (append (and v (list (cx-void v))) (run-cleanups *cleanups* nil)
                      (list `(return-from ,*ret-block* ,(if (eq *ret-ty* :self) *self* (none-form))))))
        (multiple-value-bind (f ty) (cx v *ret-ty*)
          (if (never-p ty) (values f ty)
              (let ((f (conv f ty *ret-ty*)))
                (if *cleanups*
                    (values (with-forms (r) (f) `(progn ,@(run-cleanups *cleanups* nil) (return-from ,*ret-block* ,r))) +never+)
                    (values `(return-from ,*ret-block* ,f) +never+))))))))

(defcx tk_break (n e)
  (let* ((l (or *loop* (cfail "must be in a loop"))) (v (opt (kid n 0))) (b (if v (branch v (lp-e l)) nil)))
    (setf (lp-brk-used l) t)
    (cond ((null v)
           ;; The loop's else clause gives its value.
           (jump (append (run-cleanups *cleanups* (lp-cleanups l))
                         (list (if (eq (lp-e l) :void) `(return-from ,(lp-brk l) nil)
                                   `(return-from ,(lp-brk l) ,(progn (let ((x (none-branch))) (push x (lp-branches l)) (br-cell x)))))))))
          (t (push b (lp-branches l))
             (with-forms (r) ((br-cell b))
               (jump (append (run-cleanups *cleanups* (lp-cleanups l)) (list `(return-from ,(lp-brk l) ,r)))))))))

(defcx tk_continue (n e)
  (let ((l (or *loop* (cfail "must be in a loop"))))
    (setf (lp-cont-used l) t)
    (jump (append (run-cleanups *cleanups* (lp-cleanups l)) (list `(return-from ,(lp-cont l) nil))))))

(defcx tk_error (n e) (values (raise-form) +never+))
(defcx tk_compile_intrinsic (n e) (cfail "compile intrinsic ~a isn't implemented" (mi-name *mi*)))
(defcx tk_compile_error (n e) (cfail "compile error"))

(defcx (tk_try tk_try_no_check) (n e)
  (destructuring-bind (body else then) (pn-kids n)
    (let* ((out (gensym "TRY")) (err (gensym "ERR")) (used nil) (outer *raise*) (cleanups *cleanups*)
           (then (opt then))
           (*cleanups* (if then (cons (lambda () (cx-void then)) *cleanups*) *cleanups*))
           (e (branch-hint (if (opt else) (list body else) (list body)) e))
           (a (let ((*raise* (lambda () (setf used t) `(return-from ,err nil)))) (branch body e)))
           (b (cond ((not used) nil)
                    ((opt else)
                     (let ((*raise* (if then (lambda () `(progn ,(let ((*cleanups* cleanups) (*raise* outer)) (cx-void then)) ,(funcall outer))) outer)))
                       (branch else e)))
                    (t (none-branch))))
           (ty (join (if b (list a b) (list a)) e))
           (form (if b `(block ,out (block ,err (return-from ,out ,(br-cell a))) ,(br-cell b)) (br-cell a))))
      (values (if then
                  (let ((then-form (let ((*cleanups* cleanups) (*raise* outer)) (cx-void then))))
                    (if (never-p ty) form (with-forms (r) (form) `(progn ,then-form ,r))))
                  form)
              ty))))

(defcx tk_with (n e)
  (destructuring-bind (elems body) (pn-kids n)
    (let ((ty nil) (*env* *env*))
      (values
       (labels ((next (es)
                  (if (null es)
                      (let ((b (branch body e))) (setf ty (join (list b) e)) (br-cell b))
                      (destructuring-bind (names init) (pn-kids (car es))
                        (multiple-value-bind (f x) (cx init nil)
                          (with-forms (v) (f)
                            (bind-ids names v x
                                      (lambda ()
                                        (let* ((outer *raise*) (cleanups *cleanups*) (env *env*))
                                          (flet ((dispose ()
                                                   (let ((*cleanups* cleanups) (*raise* outer) (*env* env))
                                                     (dispose-names (single names)))))
                                            (let* ((*cleanups* (cons #'dispose cleanups))
                                                   (*raise* (lambda () `(progn ,(dispose) ,(funcall outer))))
                                                   (f (next (cdr es))))
                                              (if (never-p ty) f
                                                  (with-forms (r) (f) `(progn ,(dispose) ,r))))))))))))))
         (next (pn-kids elems)))
       ty))))

(defun dispose-names (x)
  (if (eq (pn-id x) 'tk_tuple) `(progn ,@(mapcar (lambda (k) (dispose-names (single k))) (pn-kids x)))
      (let ((v (cdr (assoc (pn-value (kid x 0)) *env*))))
        (and v (values (cx-method-call (var-form v) (var-type v) (id "dispose") nil nil nil :void))))))

;;; match

(defcx tk_match (n e)
  (destructuring-bind (subject cases else) (pn-kids n)
    (multiple-value-bind (sf st) (cx subject nil)
      (when (never-p st) (return-from cx-match (values sf st)))
      (let* ((cs (pn-kids cases)) (out (gensym "MATCH")) (branches nil)
             ;; A case with no body has the next one's.
             (bodies (let ((next nil)) (nreverse (loop for c in (reverse cs) do (when (opt (kid c 2)) (setf next (kid c 2))) collect next))))
             (e (if (and (null e) (some #'last-literal-p bodies)) (match-hint cs bodies else st) e))
             (covered (let ((left (members-of st)))
                        (dolist (c cs) (unless (opt (kid c 1))
                                         (let ((p (pattern-type (opt (kid c 0)) st)))
                                           (when p (setf left (remove-if (lambda (m) (sub m p)) left))))))
                        (null left)))
             (ty nil))
        (values
         (with-forms (v) (sf)
           (let ((forms (loop for c in cs for body in bodies
                              collect (let ((fail (gensym "NEXT")) (used nil))
                                        (let ((f (cx-case v st (opt (kid c 0)) (opt (kid c 1)) (lambda () (setf used t) `(return-from ,fail nil))
                                                          (lambda () (let ((b (branch body e))) (push b branches)
                                                                       `(return-from ,out ,(br-cell b)))))))
                                          (if used `(block ,fail ,f) f)))))
                 (last (cond ((opt else) (let ((b (branch else e))) (push b branches) (list (br-cell b))))
                             (covered nil)
                             (t (let ((b (none-branch))) (push b branches) (list (br-cell b)))))))
             (setf ty (join branches e))
             `(block ,out ,@forms ,@last)))
         ty)))))

(defun match-hint (cs bodies else st)
  "The type of the first case whose value isn't a bare number."
  (loop for b in (append bodies (and (opt else) (list else))) for c in (append cs (list nil))
        unless (last-literal-p b)
          do (let ((ty nil) (*hoists* (list nil)))
               (cx-case 'v st (and c (opt (kid c 0))) nil (lambda () nil)
                        (lambda () (let ((*env* *env*)) (setf ty (nth-value 1 (cx b nil))) nil)))
               (when (and ty (number-type-p ty)) (return ty)))))

(defun cx-case (v st pattern guard fail k)
  (let ((*env* *env*))
    (with-hoists
      (lambda ()
        (flet ((guarded () (if guard `(progn (unless ,(cx guard nil) ,(funcall fail)) ,(funcall k)) (funcall k))))
          (if pattern (cx-pattern v st pattern fail #'guarded) (guarded)))))))

(defun pattern-type (p st)
  "The type whose every value the pattern P takes, or nil."
  (if (null p) st
      (let ((p (single p)))
        (case (pn-id p)
          ((tk_let tk_var) (if (opt (kid p 1)) (rt (kid p 1)) st))
          (tk_tuple
           (let ((n (length (pn-kids p))))
             (when (some (lambda (m) (and (tup-p m) (= n (length (tup-elems m))))) (members-of st))
               (let ((es (loop for k in (pn-kids p) for i from 0 collect (pattern-type k (nth-value 1 (tuple-elem 'v st i n))))))
                 (and (notany #'null es) (tuple-of es))))))
          ((tk_reference tk_dot tk_qualify)
           (if (dontcare-p p) st
               (let ((ty (ignore-errors (type-expr p))))
                 (and ty (nom-p ty) (eq (nom-kind ty) :primitive) (null (nom-num ty)) (null (find-method* ty (id "eq"))) ty))))))))

(defun cx-pattern (v st p fail k)
  "Match V, of type ST, against P: what K makes if it does, else FAIL."
  (let ((p (single p)))
    (case (pn-id p)
      ((tk_let tk_var)
       (let* ((ty (if (opt (kid p 1)) (rt (kid p 1)) st)) (test (type-test v st ty)) (name (pn-value (kid p 0))))
         (cond ((null test) (funcall fail))
               (t (let ((f (if (eq name (id "_")) (funcall k)
                               (bind-local (gensym (symbol-name name)) name ty
                                           (conv v st ty) (eq (pn-id p) 'tk_var) k))))
                    (if (eq test t) f `(if ,test ,f ,(funcall fail))))))))
      (tk_tuple
       (let* ((n (length (pn-kids p)))
              (possible (or (some (lambda (m) (and (tup-p m) (= n (length (tup-elems m))))) (members-of st))
                            (some (lambda (m) (and (nom-p m) (not (concrete-p m)))) (members-of st)))))
         (if (not possible) (funcall fail)
             (let* ((others (remove-if (lambda (m) (and (tup-p m) (= n (length (tup-elems m))))) (members-of st)))
                    (test (cond ((null others) t)
                                ((every #'concrete-p others)
                                 (if (vector-type-p st) `(eq (svref (truly-the simple-vector ,v) 0) +tup+)
                                     `(and (simple-vector-p ,v) (eq (svref ,v 0) +tup+))))
                                (t `(and (simple-vector-p ,v) (eq (svref ,v 0) +tup+) (= (length (truly-the simple-vector ,v)) ,(1+ n))))))
                    (body (labels ((next (ks i)
                                     (cond ((null ks) (funcall k))
                                           ((dontcare-p (single (car ks))) (next (cdr ks) (1+ i)))
                                           (t (multiple-value-bind (ef et)
                                                  (if (null (set-difference (members-of st) others))
                                                      (values `(svref (truly-the simple-vector ,v) ,(1+ i)) (bt "Any"))
                                                      (tuple-elem v st i n))
                                                (with-forms (x) (ef)
                                                  (cx-pattern x et (car ks) fail (lambda () (next (cdr ks) (1+ i))))))))))
                            (next (pn-kids p) 0))))
               (if (eq test t) body `(if ,test ,body ,(funcall fail)))))))
      (t (cond ((dontcare-p p) (funcall k))
               (t (let ((test (value-pattern v st p)))
                    (cond ((eq test t) (funcall k)) ((null test) (funcall fail))
                          (t `(if ,test ,(funcall k) ,(funcall fail)))))))))))

(defun value-pattern (v st p)
  "A form: does V equal the value of the expression P?"
  (let ((ty (and (member (pn-id p) '(tk_reference tk_dot tk_qualify)) (type-expr p))))
    (if (and ty (nom-p ty) (eq (nom-kind ty) :primitive) (null (nom-num ty)) (null (find-method* ty (id "eq"))))
        (type-test v st ty)
        (multiple-value-bind (pf pt) (cx p (if (literal-p p) st nil))
          (let ((k (rep pt)))
            (cond
              ((never-p pt) pf)
              ((or (raw-p k) (eq k :bool))
               (let ((test (type-test v st pt)))
                 (and test (let ((eq (with-forms (x y) (pf (conv v st pt)) (arith := k y x)))) (if (eq test t) eq `(and ,test ,eq))))))
              (t
               ;; pattern == value, if the value is something the pattern's eq takes.
               (let ((cand (find-call pt (id "eq") nil)))
                 (let* ((want (first (signature (car cand) (cdr cand)))) (test (type-test v st want)))
                   (and test
                        (let ((eq (values (cx-method-call pf pt (id "eq") nil (list (cons (conv v st want) want)) nil nil))))
                          (if (eq test t) eq `(and ,test ,eq)))))))))))))

;;; Lambdas and object literals

(defun free-names (node)
  "The names NODE mentions that are locals around it, and whether it
captures `this'."
  (let ((names nil))
    (labels ((walk (n)
               (when (pn-p n)
                 (when (eq (pn-id n) 'tk_reference)
                   (let ((name (pn-value (kid n 0)))) (when (or (assoc name *env*) (and *self-nom* (self-field name))) (pushnew name names))))
                 (mapc #'walk (pn-kids n)))))
      (walk node))
    (nreverse names)))

(defun make-closure (ent captures inits)
  "A new object of the class ENT made here, with fields for CAPTURES, each
(NAME FORM TYPE); INITS are the forms of its own fields."
  (setf (ent-fields ent)
        (append (ent-fields ent) (loop for (name nil ty) in captures collect (make-fld :name name :type ty))))
  (let ((nom (nominal ent)))
    (values (if (and (null captures) (null inits)) (prim-const nom)
                `(vector ',(desc-for nom) ,@inits ,@(mapcar #'second captures)))
            nom)))

(defun capture-names (names given)
  (loop for name in names unless (assoc name given)
        collect (let ((v (cdr (assoc name *env*))))
                  (if v (list name (var-form v) (var-type v))
                      (cons name (multiple-value-list (field-ref *self* (self-field name))))))))

(defcx (tk_lambda tk_barelambda) (n e)
  (destructuring-bind (cap name tps params caps ret partial body &rest r) (pn-kids n)
    (declare (ignore cap r))
    (let* ((given (loop for c in (opt-kids caps)
                        collect (if (eq (pn-id c) 'tk_this)
                                    (multiple-value-bind (f ty) (this-value) (list (id "this") f ty))
                                    (destructuring-bind (cn ct cv) (pn-kids c)
                                      (let ((name (pn-value cn)))
                                        (multiple-value-bind (f ty)
                                            (if (opt cv) (cx cv (and (opt ct) (rt ct)))
                                                (let ((v (cdr (assoc name *env*))))
                                                  (if v (values (var-form v) (var-type v))
                                                      (let ((f (or (self-field name) (cfail "can't capture '~a'" name)))) (field-ref *self* f)))))
                                          (let ((want (if (opt ct) (rt ct) ty))) (list name (conv f ty want) want))))))))
           (mname (if (opt name) (pn-value name) (id "apply")))
           (wanted (multiple-value-list (lambda-wants e mname (length (opt-kids params)))))
           (wants (first wanted))
           (ent (make-ent :name (mkid (format nil "lambda:~a" (pn-line n))) :kind :class :mod *mod* :tenv *tenv*))
           (mn (make-mn :name mname :kind :fun :tparams (opt-kids tps) :ent ent :line (pn-line n)
                        :params (loop for p in (opt-kids params) for i from 0
                                      collect (list (pn-value (kid p 0)) (or (opt (kid p 1)) (nth i wants) (cfail "a lambda parameter must have a type")) (opt (kid p 2))))
                        :ret (or (opt ret) (and (some (lambda (p) (none-p (kid p 1))) (opt-kids params)) (second wanted)))
                        :partial (and (opt partial) t) :body body)))
      (push mn (ent-method-list ent))
      (setf (gethash mname (ent-methods ent)) (list mn))
      (make-closure ent (append given (capture-names (free-names body) given)) nil))))

(defun lambda-wants (e name n)
  "The parameter types of the function type wanted, for a lambda that leaves them out."
  (dolist (m (and (ty-p e) (members-of e)))
    (when (nom-p m)
      (let ((c (first (find-method* m name))))
        (when (and c (= n (length (mn-params (car c)))) (null (mn-tparams (car c))))
          (return (signature (car c) (cdr c))))))))

(defcx tk_object (n e)
  (destructuring-bind (cap provides members) (pn-kids n)
    (declare (ignore cap))
    (let* ((actor (some (lambda (m) (eq (pn-id m) 'tk_be)) (opt-kids members)))
           (ent (make-ent :name (mkid (format nil "object:~a" (pn-line n))) :kind (if actor :actor :class)
                          :mod *mod* :tenv *tenv* :provides (and (opt provides) (kid provides 0))))
           (free (free-names members)))
      (add-members ent members)
      (let ((inits (loop for f in (ent-fields ent)
                         collect (let ((ty (rt (fld-type f))))
                                   (if (fld-init f) (prog1 (cx-as (fld-init f) ty) (setf (fld-init f) nil)) 0))))
            (own (mapcar #'fld-name (ent-fields ent))))
        (make-closure ent (capture-names (remove-if (lambda (x) (or (member x own) (gethash x (ent-methods ent)))) free) nil) inits)))))

(defun cx-partial (recv name targs pos named)
  "recv~name(args): a lambda taking the arguments not given."
  (multiple-value-bind (f x) (let ((ty (type-expr recv))) (if ty (type-value ty nil) (cx recv nil)))
    (let* ((cand (find-call x name targs)) (mn (car cand)) (line (or *line* 0))
           (ptypes (if (nom-p x) (mi-ptypes (get-mi x cand targs)) (signature mn (cdr cand) targs)))
           (ent (make-ent :name (mkid (format nil "partial:~a" name)) :kind :class :mod *mod* :tenv *tenv*))
           (caps (list (list (mkid "$recv") f x))) (left nil) (args nil))
      (loop for (pname nil d) in (mn-params mn) for ty in ptypes for i from 0
            do (let ((a (or (nth i pos) (let ((x (find pname named :key (lambda (a) (pn-value (kid a 0)))))) (and x (kid x 1))))))
                 (when (and a (dontcare-p (single a))) (setf a nil))
                 (let ((v (mkid (format nil "$~d" i))))
                   (if a (push (list v (cx-as a ty) ty) caps) (push (list v ty d) left))
                   (push (make-pn 'tk_seq nil line (list (make-pn 'tk_reference nil line (list (make-pn 'tk_id v line))))) args))))
      (let* ((ref (make-pn 'tk_reference nil line (list (make-pn 'tk_id (mkid "$recv") line))))
             (callee (make-pn 'tk_dot nil line (list ref (make-pn 'tk_id name line))))
             (none (make-pn 'tk_none nil line))
             (callee (if targs (make-pn 'tk_qualify nil line (list callee (make-pn 'tk_typeargs nil line targs))) callee))
             (body (make-pn 'tk_call nil line (list callee (if args (make-pn 'tk_positionalargs nil line (nreverse args)) none) none none)))
             (m (make-mn :name (id "apply") :kind :fun :ent ent :line line :params (nreverse left)
                         :ret (if (nom-p x) (mi-ret (get-mi x cand targs)) (nth-value 1 (signature mn (cdr cand) targs)))
                         :partial (mn-partial mn) :body (make-pn 'tk_seq nil line (list body)))))
        (push m (ent-method-list ent))
        (setf (gethash (id "apply") (ent-methods ent)) (list m))
        (make-closure ent (reverse caps) nil)))))

;;; C functions

(defvar *ffi* (make-hash-table :test 'equal) "C functions given in Lisp: name to a function making a form.")
(defmacro defffi (name (&rest args) &body body)
  `(setf (gethash ,name *ffi*) (lambda (,@args) ,@(unless (eq (car (last args)) 'r) `((declare (ignorable ,@args)))) ,@body)))

(defun ffi-decl (name)
  (gethash name (pkg-ffi (mod-pkg *mod*))))

(defun cx-ffi-arg (a want)
  "The argument A's form and type, and how to store it back if it is
`addressof' a variable."
  (let ((a* (single a)))
    (if (eq (pn-id a*) 'tk_address)
        (let ((x (single (kid a* 0))))
          (multiple-value-bind (f ty) (cx x nil)
            (values `(vector ,f) (or want (bt "Any"))
                    (lambda (v)
                      (let ((r (cx-ffi-back v ty))) (if (eq (pn-id x) 'tk_reference)
                                                        (let ((var (cdr (assoc (pn-value (kid x 0)) *env*))))
                                                          (if var `(setq ,(var-form var) ,r)
                                                              (cx-place-set x r ty)))
                                                        nil))))))
        (cx a want))))
(defun cx-ffi-back (v ty) (raw-read `(svref (truly-the simple-vector ,v) 0) ty))
(defun cx-place-set (x r ty)
  (declare (ignore ty))
  `(setf (svref (truly-the simple-vector ,*self*) ,(second (self-field (pn-value (kid x 0))))) ,r))

(defcx tk_fficall (n e)
  (destructuring-bind (name targs pos named q) (pn-kids n)
    (declare (ignore named))
    (let* ((s (if (symbolp (pn-value name)) (symbol-name (pn-value name)) (octets-string (pn-value name))))
           (decl (ffi-decl s))
           (ret (rt (or (first (opt-kids targs)) (and decl (first (pn-kids (kid decl 1)))) (cfail "@~a isn't declared" s))))
           (ptypes (and decl (loop for p in (opt-kids (kid decl 2)) unless (eq (pn-id p) 'tk_ellipsis) collect (rt (kid p 1)))))
           (args (loop for a in (opt-kids pos) for i from 0
                       collect (multiple-value-bind (f ty back) (cx-ffi-arg a (nth i ptypes))
                                 (let ((want (nth i ptypes)))
                                   (if (and want (raw-p (rep want))) (list (conv f ty want) want) (list f ty back))))))
           (native (gethash s *ffi*)))
      (values (call-with-forms (mapcar #'first args)
                               (lambda (&rest as)
                                 (let ((form (if native (apply native as) (c-call s as (mapcar #'second args) ret))))
                                   (let ((backs (loop for x in args for a in as when (third x) collect (funcall (third x) a))))
                                     (when backs (setf form `(prog1 ,form ,@backs))))
                                   (if (opt q) (checked form t ret) (if (raw-p (rep ret)) `(truly-the ,(rep-type (rep ret)) (values ,form)) form)))))
              ret))))

(defun c-type (ty)
  (let ((k (rep ty)))
    (case k (:f64 'double) (:f32 'single-float) (:bool '(boolean 8)) (:ptr 'sb-sys:system-area-pointer)
      (:dyn (if (eq ty (bt "None")) 'sb-alien:void 'sb-sys:system-area-pointer))
      (t (list (if (num-sign k) 'sb-alien:signed 'sb-alien:unsigned) (num-bits k))))))

(defun ptr-sap (p)
  "The address of P, whose vector is pinned."
  (multiple-value-bind (v o) (ptr-parts p)
    (cond ((integerp v) (sb-sys:int-sap (+ v o)))
          ((typep v 'octets) (sb-sys:sap+ (sb-sys:vector-sap v) o))
          (t (error "can't pass this pointer to C")))))
(defun ptr-vec (p) (values (ptr-parts p)))

(defun c-string (sap)
  "A copy of the C string at SAP."
  (if (= 0 (sb-sys:sap-int sap)) 0
      (let* ((n (loop for i from 0 until (= 0 (sb-sys:sap-ref-8 sap i)) finally (return i))) (v (make-octets (1+ n))))
        (dotimes (i (1+ n) v) (setf (aref v i) (sb-sys:sap-ref-8 sap i))))))

(defun c-call (name args types ret)
  (let* ((ptrs (loop for a in args for ty in types when (member (rep ty) '(:ptr :dyn)) collect a))
         (call `(sb-alien:alien-funcall
                 (sb-alien:extern-alien ,name (function ,(c-type ret) ,@(mapcar #'c-type types)))
                 ,@(loop for a in args for ty in types collect (if (member (rep ty) '(:ptr :dyn)) `(ptr-sap ,a) a)))))
    (let ((form (if (eq (rep ret) :ptr) `(c-string ,call) call)))
      (loop for p in ptrs do (setf form (let ((g (gensym "PIN"))) `(let ((,g (ptr-vec ,p))) (sb-sys:with-pinned-objects (,g) ,form)))))
      (if (eq ret (bt "None")) `(progn ,form ,(none-form)) form))))

;;; Inlining

(defparameter *inline-weight* 16 "Nodes in a body to put in its callers.")

(defun weight (n)
  "How big N is; a lot if it can't be inlined."
  (if (not (pn-p n)) 0
      (case (pn-id n)
        ((tk_lambda tk_barelambda tk_object tk_try tk_with tk_for tk_repeat tk_while tk_location tk_ifdef) 1000)
        ((tk_id tk_none tk_seq tk_semi) (reduce #'+ (mapcar #'weight (pn-kids n))))
        (t (1+ (reduce #'+ (mapcar #'weight (pn-kids n))))))))

(defun inlinable-p (mi)
  (let ((mn (mi-mn mi)))
    (and (mn-body mn)
         (not (eq (mn-kind mn) :be))
         (not (eq (nom-kind (mi-nom mi)) :actor))
         (< (length *inlining*) 5)
         (not (member mi *inlining*))
         (<= (or (mn-weight mn) (setf (mn-weight mn) (weight (mn-body mn)))) *inline-weight*)
         (or (not (eq (mn-kind mn) :new))
             (<= (loop for f in (field-table (mi-nom mi)) sum (if (fld-init (fourth f)) (weight (fld-init (fourth f))) 0)) *inline-weight*)))))

(defun inline-call (mi self args void)
  (declare (ignore void))
  (let ((*inlining* (cons mi *inlining*)) (*cleanups* nil) (*loop* nil))
    (body-form mi self args)))

(defun body-form (mi self args)
  "MI's body, with SELF and ARGS for its receiver and parameters."
  (let* ((mn (mi-mn mi)) (nom (mi-nom mi)) (ctor (eq (mn-kind mn) :new))
         (makes (and ctor (not (nom-num nom)) (not (eq (nom-kind nom) :primitive))))
         (self (if (and makes (null self)) (gensym "SELF") self)) (fresh makes)
         (*mi* mi) (*self* (cond (self self) ((nom-num nom) (dummy (rep nom))) (t (prim-const nom)))) (*self-nom* nom)
         (*mod* (mi-mod mi)) (*tenv* (mi-tenv mi)) (*ret-block* (gensym "RET")) (*ret-used* nil)
         (*ret-ty* (cond (makes :self) ((and ctor (not (nom-num nom))) :self) (t (mi-ret mi))))
         (*env* (loop for p in (mn-params mn) for a in args for ty in (mi-ptypes mi)
                      collect (cons (first p) (make-var a ty))))
         (body (mn-body mn))
         (form (cond
                 ((null body) (cfail "~a has no body" (mi-name mi)))
                 ((eq *ret-ty* :self) `(progn ,(cx-void body) ,*self*))
                 ((eq *ret-ty* (bt "None")) `(progn ,(cx-void body) ,(none-form)))
                 (t (cx-as body *ret-ty*))))
         (form (if *ret-used* `(block ,*ret-block* ,form) form)))
    (if fresh
        `(let ((,self (vector ',(desc-for nom) ,@(mapcar (constantly 0) (field-table nom)))))
           ,@(let ((*env* nil)) (field-inits nom self))
           ,form)
        form)))

;;; Compiling a method

(defvar *compiled* 0) (defvar *compile-time* 0) (defvar *form-time* 0)
(defvar *show* (sb-posix:getenv "CL_SHANKS_SHOW"))

(defparameter *policy*
  '(optimize (speed 0) (safety 0) (debug 0) (compilation-speed 2) (space 1)
    (sb-ext:inhibit-warnings 3)))

(defvar *null* (make-broadcast-stream))
(defun compile-form (form &optional (name "adapter"))
  (let ((start (get-internal-real-time)) (form `(lambda ,(second form)
               ,@(and (find-symbol "PROFILE-RUN" :cl-shanks) (list (list 'declare (list (find-symbol "LAMBDA-FOR-DEFUN" :sb-c) (mkid name)))))
               (declare ,*policy* (sb-ext:muffle-conditions warning sb-ext:compiler-note)) ,@(cddr form))))
    (when *show* (let ((*print-length* 12) (*print-level* nil) (*print-circle* nil) (*print-case* :downcase)) (format *error-output* "~s~%" form)))
    (incf *compiled*)
    (prog1 (let ((*error-output* *null*)) (values (compile nil form)))
      (incf *compile-time* (- (get-internal-real-time) start)))))

(defun mi-lambda (mi)
  (let* ((mn (mi-mn mi)) (nom (mi-nom mi)) (ctor (eq (mn-kind mn) :new)) (actor (eq (nom-kind nom) :actor))
         (ps (loop for p in (mn-params mn) collect (gensym (symbol-name (first p)))))
         (self (if (and ctor (not actor)) nil (gensym "SELF"))) (raised nil)
         (*raise* (lambda () (setf raised t) '(return-from %fn (+err+))))
         (*inlining* (list mi)) (*cleanups* nil) (*loop* nil) (*env* nil) (*hoists* (list nil))
         (form (cond ((and (mi-native mi) (native-form mi self ps)))
                     (t (body-form* mi self ps ctor actor)))))
    `(lambda (,@(and self (list self)) ,@ps)
       (declare (ignorable ,@(and self (list self)) ,@ps))
       ,@(and self (type-decl self (rep nom)))
       ,@(loop for p in ps for ty in (mi-ptypes mi) append (type-decl p (rep ty)))
       ,(if raised `(block %fn ,form) form))))

(defun body-form* (mi self ps ctor actor)
  (if (and ctor actor)
      ;; The object is there already: its fields, then the body.
      (let* ((nom (mi-nom mi)) (*self-nom* nom) (*mod* (mi-mod mi)) (*tenv* (mi-tenv mi)) (*mi* mi)
             (inits (field-inits nom self)))
        `(progn ,@inits
                ,(let* ((*self* self) (*ret-block* (gensym "RET")) (*ret-used* nil) (*ret-ty* :self)
                        (*env* (loop for p in (mn-params (mi-mn mi)) for a in ps for ty in (mi-ptypes mi) collect (cons (first p) (make-var a ty))))
                        (f (cx-void (mn-body (mi-mn mi)))))
                   (if *ret-used* `(block ,*ret-block* ,f) f))))
      (body-form mi self ps)))

(defun compile-mi (mi)
  (unless (eq t (mi-code mi))
    (let* ((start (get-internal-real-time)) (before *compile-time*)
           (fn (handler-case (let ((form (mi-lambda mi)))
                               (when *show* (format *error-output* "~&;; ~a~%" (mi-name mi)))
                               (compile-form form (mi-name mi)))
                 (pony-compile-error (c)
                   (let ((text (format nil "~a (in ~a)" c (mi-name mi))))
                     (lambda (&rest args) (declare (ignore args)) (error 'pony-compile-error :text text)))))))
      (incf *form-time* (- (get-internal-real-time) start (- *compile-time* before)))
      (cond ((or (eq (mi-kind mi) :be) (and (eq (mi-kind mi) :new) (eq (nom-kind (mi-nom mi)) :actor)))
             (setf (mi-code mi) fn))
            (t (setf (mi-fn mi) fn (mi-code mi) t))))))
