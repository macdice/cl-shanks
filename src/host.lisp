;;;; host.lisp --- What the shared rules ask of a checker.
;;;;
;;;; Γ and its parts, the operations the rules file declares, the two
;;;; judgments it leaves to the host, and the program around them: which
;;;; definitions are checked and in what order, and which errors ponyc
;;;; would get as far as reporting.  Where the shared files don't say
;;;; what to do, "Unspecified" says so and what is done.

(in-package :cl-shanks.check)

;;; Γ

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defparameter *gamma-parts*
    (mapcar #'rsym '("env" "state" "unset" "reported" "breaks" "continues" "error-states" "exits" "absorbed" "loop" "loop-env"
                     "loop-fields" "loop-value-used" "consumed-fields" "assignments" "assignment-consumes" "line" "lambda-unset"
                     "outer-env" "declared" "uses-value" "infer-targs" "constraint-mode" "matching" "shorthand" "strict-generics"
                     "errors" "ctor-receiver" "try-env" "in-try" "ifdef-cond" "can-error" "error-count" "recover" "tails" "expanding"
                     "ffi-functions" "finding-in" "nominal-pending" "tparams" "this-context" "entity" "method" "result" "package"
                     "this" "this-cap" "outer-method" "file")))
  (defun gamma-var (k) (if (member k *gamma-parts*) (intern (format nil "Γ/~a" k) :cl-shanks.check) (error "Γ has no part ~a" k))))
(macrolet ((def () `(progn ,@(loop for k in *gamma-parts* collect `(defvar ,(gamma-var k) nil))))) (def))
(defmacro gamma (k) (gamma-var k))
(defmacro let-gamma (bindings &body body)
  `(let ,(loop for (k v) in bindings collect (list (gamma-var k) v)) ,@body))

(defvar *value-used* t "Whether the value of the expression being checked is used.")
(defvar *part-failed* nil "A cell, set once a part of the expression being checked has failed.")
(defvar *partial-world* nil)
(defvar *entities* nil) (defvar *by-package* nil) (defvar *file-uses* nil) (defvar *canonical* nil) (defvar *by-canonical* nil)
(defvar *declarations* nil) (defvar *targets* nil) (defvar *sendable-args* nil) (defvar *path-keys* nil)
(defvar *target-flags* '("linux" "x86" "lp64" "littleendian"))
(defvar *codegen* t)

;;; Locals

(defstruct local name type kind recover line)
(declaim (inline find-local))
(defun find-local (x) (find x (gamma #%env) :key #'local-name))
(defun |OP/bind| (x type kind defined)
  (let ((v (make-local :name x :type type :kind kind :recover (gamma #%recover) :line (gamma #%line))))
    (push v (gamma #%env))
    (push (list* v defined nil) (gamma #%state))
    v))
(defmacro defparts (name (x) &body parts)
  "An operation that gives a part of X, by name."
  `(progn
     (defun ,name (,x part)
       (and ,x (case part ,@parts (t (error "~a has no part ~a" ',name part)))))
     (define-compiler-macro ,name (&whole form v part)
       (let ((p (and (consp part) (eq (car part) 'quote) (assoc (second part) ',parts))))
         (if p `(let ((,',x ,v)) (and ,',x (progn ,@(cdr p)))) form)))))
(defparts |OP/local-part| (v)
  (#%name (local-name v)) (#%type (local-type v)) (#%kind (local-kind v)) (#%recover (local-recover v)) (#%line (local-line v)))
(defparts |OP/method-part| (m)
  (#%kind (meth-kind m)) (#%name (meth-name m)) (#%cap (meth-cap m)) (#%bare (and (meth-bare m) t)) (#%tparams (meth-tparams m))
  (#%params (meth-params m)) (#%ret (meth-ret m)) (#%partial (meth-partial m)) (#%guard (meth-guard m)) (#%body (meth-body m))
  (#%annotations (meth-annotations m)) (#%entity (meth-entity m)) (#%line (meth-line m)))
(defparts |OP/entity-part| (e)
  (#%kind (ent-kind e)) (#%name (entity-name e)) (#%tparams (ent-tparams e)) (#%provides (ent-provides e)) (#%fields (ent-fields e))
  (#%methods (ent-methods e)) (#%specialisations (ent-specialisations e)) (#%alias (ent-alias e)) (#%cap (ent-cap e))
  (#%annotations (ent-annotations e)) (#%package (ent-package e)) (#%file (ent-file e)) (#%line (ent-line e))
  (#%default-ctor (default-ctor e)))
(defun |OP/make-method| (kind name ret partial bare) (make-meth :kind kind :name name :ret ret :partial partial :bare bare))

(defun default-ctor (e)
  (and (member (ent-kind e) '(#%class #%struct #%primitive #%actor))
       (notany (lambda (m) (or (eq (meth-kind m) '#%new) (eq (meth-name m) '#%create))) (ent-methods e))
       (not (find '#%create (ent-fields e) :key #'second))
       (or (ent-ctor e)
           (setf (ent-ctor e) (make-meth :kind '#%new :name '#%create :entity e :body (list '#%seq)
                                         :cap (and (member (ent-kind e) '(#%class #%struct)) '#%iso))))))

(defun |OP/context| (part)
  (ecase part
    (#%entity (gamma #%entity)) (#%method (gamma #%method)) (#%outer-method (or (gamma #%outer-method) (gamma #%method)))
    (#%this-context (gamma #%this-context)) (#%partial-world *partial-world*) (#%this (gamma #%this)) (#%result (gamma #%result))
    (#%this-cap (gamma #%this-cap)) (#%matching (gamma #%matching)) (#%ctor-receiver (gamma #%ctor-receiver))
    (#%shorthand (gamma #%shorthand)) (#%explain nil) (#%recover (gamma #%recover)) (#%loop (gamma #%loop))
    (#%lambda (and (gamma #%outer-env) t)) (#%inferring-targs (gamma #%infer-targs)) (#%value-used *value-used*)
    (#%package (gamma #%package)) (#%file (gamma #%file)) (#%line (gamma #%line)) (#%target *target-flags*) (#%codegen *codegen*)))

(defun |OP/path-key| (entry)
  (or (gethash entry *path-keys*) (setf (gethash (copy-tree entry) *path-keys*) (make-local :name '#%path :kind '#%let))))

;;; Nodes

(defun node-line (n) (or (gethash n *statement-lines*) (gethash n *node-lines*)))
(defun children (n)
  (if (eq (car n) '#%if)
      (append (loop for (c . b) in (second n) collect c collect b) (list (third n)))
      (loop with l = (if (consp (car n)) n (cdr n)) while l
            if (consp l) collect (pop l) else collect (shiftf l nil))))
(defparts |OP/node-part| (n)
  (#%cap (car (gethash n *caps*)))
  (#%object-cap (let ((c (gethash n *caps*))) (and (consp (cdr c)) (cadr c))))
  (#%partial (let ((c (gethash n *caps*))) (and (consp (cdr c)) (cddr c))))
  (#%eph (let ((c (gethash n *caps*))) (and (symbolp (cdr c)) (cdr c))))
  (#%call-partial (gethash n *partial*)) (#%tparams (gethash n *lambda-tparams*)) (#%bare (and (gethash n *bare*) t))
  (#%intrinsic (gethash n *intrinsics*)) (#%annotations (gethash n *annotations*)) (#%hygienic (gethash n *hygienic*))
  (#%entity (gethash n *lambdatypes*)) (#%sendable-args (gethash n *sendable-args*)) (#%line (node-line n))
  (#%children (and (consp n) (children n))) (#%target (gethash n *targets*))
  (#%declarations
   (and (eq (car n) '#%ffi)
        (loop for d in (reverse (gethash (cons (and (gamma #%entity) (ent-package (gamma #%entity))) (second n)) *declarations*))
              collect (list (second d) (third d) (fourth d) (seventh d))))))
(defun |OP/note| (kind n v)
  (ecase kind (#%type) (#%target (when (consp n) (setf (gethash n *targets*) v))) (#%sendable-args (setf (gethash n *sendable-args*) t)))
  nil)
(defun |OP/node-like| (n like)
  (when (gethash like *partial*) (setf (gethash n *partial*) t))
  (let ((l (gethash like *statement-lines*))) (when l (setf (gethash n *statement-lines*) l)))
  nil)
(defun |OP/throw-intrinsic| () (throw 'intrinsic nil))

;;; Definitions, by name

(defun entity-name (e) (or (and *canonical* (gethash e *canonical*)) (ent-name e)))
(defstruct (scope (:constructor make-scope (package file))) package file (found (make-hash-table :test 'eq)))
(defvar *scopes* nil "What names mean in each package and file so far; the last used first.")
(defun |OP/entity| (x)
  (let* ((p (gamma #%package)) (f (gamma #%file))
         (s (or (let ((s (car *scopes*))) (and s (eq (scope-package s) p) (eq (scope-file s) f) s))
                (let ((s (or (find-if (lambda (s) (and (eq (scope-package s) p) (eq (scope-file s) f))) *scopes*) (make-scope p f))))
                  (setf *scopes* (cons s (delete s *scopes*)))
                  s))))
    (or (gethash x (scope-found s))
        (let ((e (find-entity x))) (when e (setf (gethash x (scope-found s)) e)) e))))
(defun find-entity (x)
  (let* ((s (symbol-name x)) (dot (position #\. s :from-end t)) (short (if dot (name-of (subseq s (1+ dot))) x)))
    (flet ((own (pkg) (let ((h (gethash pkg *by-package*))) (and h (gethash short h)))))
      (or (gethash x *by-canonical*)
          (and dot (let ((p (cdr (assoc (subseq s 0 dot) (gethash (gamma #%file) *file-uses*) :test #'equal)))) (and p (own p))))
          (and (gamma #%package) (own (gamma #%package)))
          (loop for (alias . pkg) in (gethash (gamma #%file) *file-uses*) thereis (and (null alias) (own pkg)))
          (gethash short *entities*)
          (and (prefix-p "$" s) (gethash x *object-entities*))))))
(defun builtin-type (x) (if (|OP/entity| x) (list '#%nom x nil '#%val nil) (list '#%unknown)))
(define-compiler-macro builtin-type (x) `(if (|OP/entity| ,x) (list '#%nom ,x nil '#%val nil) '(#%unknown)))

;;; Reporting

(defun show (x)
  "X as a message has it."
  (typecase x (string x) (symbol (symbol-text x)) (integer (princ-to-string x)) (float (format nil "~f" x))
            (cons (with-output-to-string (o)
                    (write-char #\( o)
                    (loop (write-string (show (pop x)) o) (cond ((null x) (return)) ((atom x) (format o " . ~a" (show x)) (return)) (t (write-char #\Space o))))
                    (write-char #\) o)))
            (t (princ-to-string x))))
(defun fill-in (fmt args)
  (with-output-to-string (o)
    (loop with i = 0 for j = (search "%s" fmt :start2 i) do (write-string fmt o :start i :end j)
          while j do (write-string (show (pop args)) o) (setf i (+ j 2)))))

(defun message-parts (fmt)
  "What is between the directives of a printf format."
  (let ((out nil) (i 0) (n (length fmt)))
    (loop (let ((j (position #\% fmt :start i)))
            (push (subseq fmt i j) out)
            (unless j (return (nreverse out)))
            (setf i (min n (1+ (or (position-if #'alpha-char-p fmt :start (1+ j)) (1- n)))))
            (loop while (and (< i n) (find (char fmt (1- i)) "lz") (find (char fmt i) "luzd")) do (incf i))))))
(defparameter *message-parts* (loop for (f p) in *messages* collect (cons (message-parts f) p)))
(defun fits-parts (parts s)
  "The length of the text of PARTS, if S can be made of them, else nil."
  (let ((i 0) (n (length s)) (len 0))
    (loop for (p . more) on parts for first = t then nil
          do (incf len (length p))
             (cond (first (unless (prefix-p p s) (return-from fits-parts nil)) (setf i (length p)) (unless (or more (= i n)) (return-from fits-parts nil)))
                   ((null more) (let ((at (- n (length p)))) (unless (and (>= at i) (string= p s :start2 at)) (return-from fits-parts nil))))
                   (t (let ((j (search p s :start2 i))) (unless j (return-from fits-parts nil)) (setf i (+ j (length p)))))))
    len))
(defparameter *text-passes* (make-hash-table :test 'equal))
(defparameter *none-of-ponycs*
  ;; Messages of the rules that ponyc hasn't, or that are the host's own.
  '(("which differs from 'this' only by case" #%scope) ("before the field is reassigned." #%verify) ("invalid provides type. Can only be" #%syntax)
    ("Cannot consume a field on the left-hand side" #%verify) ("names the type parameter" #%scope) ("Use scheme" #%package)
    ("cdefine:" #%package) ("cincludedir:" #%package)))
(defun best-pass (s messages)
  "The pass of the one of MESSAGES, (PARTS . PASS)s, with most text in common with S, if any fits."
  (let ((best -1) (pass nil))
    (loop for (parts . p) in messages for len = (fits-parts parts s) when (and len (> len best)) do (setf best len pass p))
    (values pass best)))
(defun text-pass (s)
  "The pass that gives the message S, going by its text."
  (multiple-value-bind (p found) (gethash s *text-passes*)
    (if found p
        (setf (gethash s *text-passes*)
              (or (second (find-if (lambda (x) (search (first x) s)) *none-of-ponycs*))
                  (multiple-value-bind (p n) (best-pass s *message-parts*) (and (> n 6) p))
                  '#%expr)))))

(defstruct (flaw (:type list)) file line text pass)
(defun late-pass-p (p) (> (pass-index p) (pass-index '#%final)))
(defun literal-type-p (e)
  "Whether the definition E is an object literal's."
  (and e (prefix-p "$" (symbol-name (ent-name e)))))
(defvar *method-start* nil "Γ's errors when the check of the method began.")
(defun report (text &optional pass)
  (let* ((pass (or pass (text-pass text)))
         ;; Unspecified: ponyc makes a lambda or object literal a type, and
         ;; runs its passes on that, only when its expr pass gets there.
         (pass (if (and (or (gamma #%outer-env) (literal-type-p (gamma #%entity))) (< (pass-index '#%syntax) (pass-index pass) (pass-index '#%expr))) '#%expr pass)) (e (make-flaw :file (gamma #%file) :line (gamma #%line) :text text :pass pass)))
    ;; Unspecified: ponyc checks no further an expression a part of which
    ;; has failed, so what its expr pass would say of it is left out.
    (unless (or (and (car *part-failed*) (>= (pass-index pass) (pass-index '#%expr)))
                ;; Unspecified: these two are reported once for a line.
                (and (member text '("left side must be something that can be assigned to"
                                    "Cannot reference consumed field or a field of the same type after consume or in any function called.")
                             :test #'string=)
                     (member e (gamma #%errors) :test #'equal)))
      (push e (gamma #%errors)))
    nil))
(defun rules-report (judgment rule fmt args pass)
  (declare (ignore rule))
  ;; Unspecified: ponyc's verify pass goes no further with a method than
  ;; its first error, but for those of its fields left undefined.
  (unless (and (sym-is judgment "fields-set")
               (loop for es on (gamma #%errors) until (eq es *method-start*)
                     thereis (and (eq (flaw-pass (car es)) '#%verify) (not (search "undefined" (flaw-text (car es)))))))
    (let ((text (fill-in fmt args)))
      (report text (if (consp pass)
                       (earliest (mapcar #'second (or (remove-if-not (lambda (m) (fits-parts (message-parts (first m)) text)) pass) pass)))
                       pass)))))

;;; Judgments with something around their rules

(defparameter *passing-value* '(#%seq #%if #%ifdef #%iftype #%while #%repeat #%for #%match #%try #%recover #%break #%with)
  "Expressions whose value is that of a part of them.")
(defun |J/expr| (e expected)
  ;; Unspecified: the line, whether the value is used, and what a failed
  ;; part does.
  (let* ((before (gamma #%errors))
         (type (let ((*part-failed* (list nil)) (*value-used* (gamma #%uses-value)))
                 (let-gamma ((#%line (or (and (consp e) (node-line e)) (gamma #%line)))
                             (#%uses-value (cond ((eq (head e) '#%break) (gamma #%loop-value-used))
                                                 ((member (head e) *passing-value*) (gamma #%uses-value))
                                                 (t t))))
                   (nth-value 1 (|JR/expr| e expected))))))
    (when (and *part-failed*
               (loop for es on (gamma #%errors) until (eq es before)
                     thereis (let ((p (flaw-pass (car es))))
                               (and (eq p '#%expr) (string/= (flaw-text (car es)) "can't reference a method without calling it")))))
      (setf (car *part-failed*) t))
    (values t type)))

(defun |J/subtype| (a b)
  ;; Unspecified: the benefit of the doubt, unless Γ's strict-generics.
  (or (|JR/subtype| a b) (and (not (gamma #%strict-generics)) (or (|J/has-param-p| a) (|J/has-param-p| b)))))
(defun |J/eqtype| (a b)
  (or (equal a b) (equal a '(#%unknown)) (equal b '(#%unknown)) (and (|J/subtype| a b) (|J/subtype| b a))))
(defun |J/method-sub| (a b)
  ;; Unspecified: this->T in signatures is for any receiver.
  (let-gamma ((#%this-cap nil)) (|JR/method-sub| a b)))
(declaim (inline series-p))
(defun series-p (k) (eq (head k) '#%series))
(defun caps-of (k)
  "The capabilities K may be, a series included, which cap-members takes for one."
  (if (series-p k) (dedupe (mapcar #'car (nth-value 1 (|J/series-results| k)))) (nth-value 1 (|J/cap-members| k))))
(defun |J/safe-to-move| (into cap dir)
  ;; Unspecified: a series is safe if every capability it may be is.
  (cond ((series-p into) (every (lambda (k) (|J/safe-to-move| k cap dir)) (caps-of into)))
        ((series-p cap) (every (lambda (k) (|J/safe-to-move| into k dir)) (caps-of cap)))
        (t (|JR/safe-to-move| into cap dir))))
(defparameter *capability-sets*
  (nthcdr 4 (find-if (lambda (f) (and (sym-is (first f) "table") (sym-is (second f) "capability-sets")))
                     (read-rules (merge-pathnames "spec/pony-0.78.2/pony-0.78.2.rules" *top*)))))
(defun |J/set-members| (k) (and (symbolp k) (cdr (assoc k *capability-sets*))))
(defun |J/subcap-generic| (a ae b be)
  (flet ((normal (k e) (nth-value 1 (|J/cap-norm| k e))) (results (s) (nth-value 1 (|J/series-results| s))))
    (cond ((and (gamma #%constraint-mode) (|J/set-members| b))
           ;; A constraint's capability set is met by any of its members.
           (subsetp (caps-of (normal a ae)) (|J/set-members| b)))
          ((and (series-p a) (series-p b))
           (let* ((a (normal a ae)) (b (normal b be)) (starts (nth-value 1 (|J/series-starts| b))))
             (every (lambda (k)
                      (or (not (member k starts))
                          (let ((x (nth-value 1 (|J/series-result-for| a k))) (y (nth-value 1 (|J/series-result-for| b k))))
                            (or (null x) (null y) (|J/subcap-eph| (car x) (cdr x) (car y) (cdr y))))))
                    (nth-value 1 (|J/series-starts| a)))))
          ((series-p a) (every (lambda (r) (|J/subcap-generic| (car r) (cdr r) b be)) (results (normal a ae))))
          ((series-p b) (every (lambda (r) (|J/subcap-generic| a ae (car r) (cdr r))) (results (normal b be))))
          (t (|J/subcap-eph| a ae b be)))))

(declaim (sb-ext:muffle-conditions style-warning))
(include-rules "spec/pony-0.78.2/pony-0.78.2.rules")

;;; Checking definitions

(defmacro j (name &rest args) `(nth-value 1 (,name ,@args)))
(defun resolve (ty &optional quiet) (j |J/resolve| ty quiet))
(defun param-ref (n) (list '#%param n (j |J/param-start| n) nil))
(defun self-type (e cap) (list '#%nom (entity-name e) (mapcar (lambda (p) (param-ref (car p))) (ent-tparams e)) cap nil))

(defun check-method (e m)
  ;; Unspecified: what Γ is when a method's check starts.
  (let-gamma ((#%entity e) (#%method m) (#%tparams (append (j |J/resolve-tparams| e m) (gamma #%tparams))))
    (let-gamma ((#%tparams (append (and (meth-guard m) (j |J/guard-refinements| (meth-guard m))) (gamma #%tparams)))
                (#%line (or (meth-line m) (gamma #%line))))
      (let* ((*part-failed* (list nil)) (*method-start* (gamma #%errors)) (kind (meth-kind m)) (ek (ent-kind e)) (cap (j |J/method-cap| m e)))
        (let-gamma ((#%this (self-type e (cond ((eq ek '#%primitive) '#%val) ((eq kind '#%fun) cap) (t '#%ref))))
                    (#%env nil) (#%state nil) (#%recover 0) (#%can-error nil) (#%error-states nil) (#%exits nil) (#%reported nil)
                    (#%loop-env nil) (#%try-env nil) (#%in-try nil) (#%ifdef-cond nil) (#%declared nil) (#%loop nil)
                    (#%this-cap (if (eq kind '#%fun) cap '#%ref)) (#%this-context (and (meth-bare m) '#%bare)) (#%outer-method m)
                    (#%outer-env nil)
                    (#%result (and (eq kind '#%fun) (meth-ret m) (j |J/this-viewed| (resolve (meth-ret m)) cap)))
                    (#%unset (and (eq kind '#%new) (mapcar #'second (remove-if #'fourth (ent-fields e))))))
          (|J/method-form| m ek)
          (|J/special-method| m ek (ent-tparams e))
          (dolist (p (meth-tparams m)) (when (second p) (|J/constraint-shape| (second p))))
          (|J/method| (meth-params m) (meth-body m) kind (gamma #%result) (meth-partial m)
                      (and (member ek '(#%trait #%interface)) t) (eq ek '#%actor)))))))

(defun |J/method-cap| (m e)
  (values t (or (meth-cap m)
                (ecase (meth-kind m)
                  (#%fun '#%box) (#%be '#%ref) (#%new (case (ent-kind e) (#%actor '#%tag) (#%primitive '#%val) (t '#%ref)))))))

(defun check-field (e f)
  (let-gamma ((#%line (or (gethash f *field-lines*) (gamma #%line))))
    (|J/name-ok| (second f))
    (let ((type (resolve (third f))))
      (when (fourth f)
        (let-gamma ((#%this (list '#%nom (entity-name e) nil '#%ref nil)) (#%method (make-meth :kind '#%new :name '#%$field))
                    (#%env nil) (#%state nil) (#%exits nil) (#%reported nil))
          (|J/field-init| (fourth f) type))))))

(defun guard-key (g m)
  "A guard made comparable with another method's: its capabilities
written in, and the method's own type parameters by position."
  (let ((tps (mapcar #'car (meth-tparams m))))
    (labels ((key (ty)
               (cond ((atom ty) ty)
                     ((and (eq (car ty) '#%nom) (= (length ty) 3))
                      (let ((i (position (second ty) tps)))
                        (list '#%nom (if i (list '#%tparam i) (second ty)) (mapcar #'key (third ty)) (gethash ty *caps*))))
                     (t (cons (car ty) (mapcar #'key (cdr ty))))))
             (walk (g) (cond ((atom g) g) ((eq (car g) '#%sub) (list '#%sub (key (second g)) (third g))) (t (cons (car g) (mapcar #'walk (cdr g)))))))
      (walk g))))

(defun inherited-specialisations (e x)
  (let ((seen (list (ent-name e))) (queue (list e)) (out nil))
    (loop while queue
          do (dolist (p (ent-provides (pop queue)))
               (let* ((n (and (eq (head p) '#%nom) (second p))) (d (and n (not (member n seen)) (gethash n *entities*))))
                 (when d
                   (push n seen) (setf queue (append queue (list d)))
                   (dolist (s (ent-specialisations d)) (when (eq (meth-name s) x) (push s out)))))))
    (nreverse out)))

(defun group-mismatch (e x specs)
  "Unspecified: what is wrong with the specialisations SPECS of E's
method X against its default, ponyc's first complaint, for method-group-match."
  (let ((d (find-if (lambda (m) (and (eq (meth-name m) x) (not (meth-guard m)))) (ent-methods e))))
    (flet ((differ (key a b) (notevery (lambda (p q) (equal (funcall key p) (funcall key q))) a b)))
      (if (null d)
          (and (not (member (ent-kind e) '(#%trait #%interface))) (null (cdr specs))
               (notany (lambda (p) (let ((ty (resolve p t))) (and (eq (head ty) '#%nom) (j |J/find-method| ty x)))) (ent-provides e))
               (format nil "'~a' has an iftype specialization but no default method (without a guard)" x))
          (some (lambda (s)
                  (cond ((and (not (meth-partial d)) (meth-partial s)) "specialization is partial but the default is not")
                        ((and (member '#%noalloc (meth-annotations d)) (not (member '#%noalloc (meth-annotations s))))
                         "specialization is not 'noalloc' but the default is")
                        ((not (eq (or (meth-cap d) '#%box) (or (meth-cap s) '#%box))) "specialization receiver capability does not match the default")
                        ((not (eq (meth-kind d) (meth-kind s))) "specialization method kind does not match the default")
                        ((/= (length (meth-tparams d)) (length (meth-tparams s))) "specialization has a different number of type parameters than the default")
                        ((differ #'second (meth-tparams d) (meth-tparams s)) "specialization type parameter constraint does not match the default")
                        ((/= (length (meth-params d)) (length (meth-params s))) "specialization has a different number of parameters than the default")
                        ((differ #'second (meth-params d) (meth-params s)) "specialization parameter type does not match the default")
                        ((let ((dr (meth-ret d)) (sr (meth-ret s)))
                           (and dr sr (not (equal dr sr))
                                (let ((dt (resolve dr t)) (st (resolve sr t)))
                                  (and dt st (not (|J/mentions-unknown| dt)) (not (|J/mentions-unknown| st)) (not (|J/subtype| st dt))))))
                         "specialization return type is not a subtype of the default return type")))
                specs)))))

(defun check-entity (e)
  ;; Unspecified: the parts of a definition, in this order.
  (let-gamma ((#%entity e) (#%package (ent-package e)) (#%file (or (ent-file e) (gamma #%file))) (#%line (or (ent-line e) 1))
              (#%tparams (append (j |J/resolve-tparams| e nil) (gamma #%tparams))))
    (|J/entity-form| e)
    (if (eq (ent-kind e) '#%type)
        (resolve (ent-alias e))
        (progn
          (dolist (p (ent-tparams e)) (when (second p) (|J/constraint-shape| (second p))))
          (dolist (p (ent-provides e)) (|J/provides| (resolve p)))
          (dolist (f (ent-fields e)) (check-field e f))
          (dolist (m (ent-methods e)) (catch 'intrinsic (check-method e m)))
          (dolist (x (remove-duplicates (mapcar #'meth-name (ent-specialisations e)) :from-end t))
            (let ((specs (remove x (ent-specialisations e) :key #'meth-name :test-not #'eq)))
              (let-gamma ((#%line (or (meth-line (car (last specs))) (gamma #%line))))
                (|J/method-group-match| (group-mismatch e x specs))
                (let* ((keys (mapcar (lambda (s) (guard-key (meth-guard s) s)) specs))
                       (inherited (remove-duplicates (set-difference* (mapcar (lambda (s) (guard-key (meth-guard s) s)) (inherited-specialisations e x)) keys)
                                                     :test #'equal :from-end t)))
                  (when (cdr (append keys inherited)) (|J/method-group| keys inherited))))))))))
(defun set-difference* (a b) (remove-if (lambda (x) (member x b :test #'equal)) a))

;;; Uses, and C

(defparameter *use-schemes* '(("package:" . t) ("lib:") ("path:") ("cincludedir:") ("cdefine:") ("test:" . t)))
(defvar *magic-paths* nil) (defvar *safe-packages* nil) (defvar *output* nil) (defvar *triple* nil) (defvar *test-use* nil)

(defun check-use (uri alias guard)
  "As the use-schemes and use-errors of spec/'s .packages say."
  (let* ((colon (position #\: uri)) (scheme (if colon (subseq uri 0 (1+ colon)) "package:")) (locator (if colon (subseq uri (1+ colon)) uri))
         (known (assoc scheme *use-schemes* :test #'string=)) (test (and (string= scheme "test:") *test-use*)))
    (flet ((is (s) (string= scheme s)))
      (cond ((null known) (report (format nil "Use scheme ~a not found" scheme)))
            ((and alias (if test (not (first test)) (not (cdr known)))) (report (format nil "Use scheme ~a may not have an alias" scheme)))
            ((and guard test (not (second test))) (report (format nil "Use scheme ~a may not have a guard" scheme)))
            ((and test (not (third test))) (report (format nil "Use scheme ~a failed for ~a" scheme locator)))
            ((and (is "cincludedir:") (string= locator "")) (report "cincludedir: requires a path"))
            ((is "cdefine:")
             (let ((x (subseq locator 0 (position #\= locator))))
               (cond ((string= x "") (report "cdefine: requires a macro name"))
                     ((not (and (or (alpha-char-p (char x 0)) (char= (char x 0) #\_)) (every (lambda (c) (or (alphanumericp c) (char= c #\_))) x)))
                      (report "cdefine: macro name (the text before '=') must be a C identifier")))))))))

(defun c-tokens (s)
  "(KIND LINE TEXT) for each token of the C source S; none if it has preprocessor lines."
  (let ((i 0) (n (length s)) (line 1) (out nil))
    (labels ((at (k) (if (< k n) (char s k) #\Nul)) (word (c) (or (alphanumericp c) (char= c #\_)))
             (upto (k) (setf line (+ line (count #\Newline s :start i :end (min k n))) i (min k n))))
      (loop while (< i n)
            do (let ((c (at i)))
                 (cond ((find c '(#\Space #\Tab #\Newline #\Return #\Page)) (upto (1+ i)))
                       ((char= c #\#) (return-from c-tokens nil))
                       ((and (char= c #\/) (char= (at (1+ i)) #\*)) (upto (let ((e (search "*/" s :start2 (+ i 2)))) (if e (+ e 2) n))))
                       ((and (char= c #\/) (char= (at (1+ i)) #\/)) (upto (or (position #\Newline s :start i) n)))
                       ((find c "\"'") (let ((e (loop for k from (1+ i) below n do (cond ((char= (at k) #\\) (incf k)) ((char= (at k) c) (return (1+ k)))) finally (return n))))
                                         (push (list :lit line nil) out) (upto e)))
                       ((word c) (let ((e (or (position-if-not (if (digit-char-p c) (lambda (x) (or (word x) (char= x #\.))) #'word) s :start i) n)))
                                   (push (if (digit-char-p c) (list :lit line nil) (list :id line (subseq s i e))) out) (upto e)))
                       ((and (char= c #\-) (char= (at (1+ i)) #\>)) (push (list :punct line "->") out) (upto (+ i 2)))
                       (t (push (list :punct line (string c)) out) (upto (1+ i)))))))
    (coerce (nreverse out) 'simple-vector)))
(defparameter *c-types* '("char" "const" "double" "float" "int" "long" "short" "signed" "unsigned" "void" "volatile" "_Bool" "static" "extern" "register" "inline" "restrict"))
(defparameter *c-keywords* (append *c-types* '("auto" "break" "case" "continue" "default" "do" "else" "enum" "for" "goto" "if" "return" "sizeof" "struct" "switch" "typedef" "union" "while")))
(defun c-undeclared (file)
  "The first name a C source uses that it doesn't declare, (LINE NAME), as clang would say."
  (let* ((ts (c-tokens (octets-string (read-octets file)))) (n (length ts)) (declared nil))
    (labels ((text (i) (and (< -1 i n) (third (svref ts i)))) (in (x l) (and x (member x l :test #'string=))) (id-p (i) (and (< -1 i n) (eq (first (svref ts i)) :id)))
             (typey (i) (loop while (equal (text i) "*") do (decf i))
               (or (in (text i) *c-types*) (and (id-p i) (in (text (1- i)) '("struct" "union" "enum")))
                   (and (id-p i) (in (text i) declared) (in (text (1- i)) '("typedef"))))))
      (dotimes (i n)
        (when (and (id-p i) (not (in (text i) *c-keywords*))
                   (or (typey (1- i)) (in (text (1- i)) '("struct" "union" "enum" "goto")) (equal (text (1+ i)) ":")
                       (and (equal (text (1- i)) ",")
                            (loop for k downfrom (- i 2) to 0 until (in (text k) '(";" "{" "}" "(" ")" "=")) thereis (in (text k) *c-types*)))))
          (push (text i) declared)))
      (dotimes (i n)
        (when (and (id-p i) (not (in (text i) *c-keywords*)) (not (in (text i) declared)) (not (in (text (1- i)) '("." "->"))))
          (return (list (second (svref ts i)) (text i))))))))

(defun files-in (dir ext)
  (sort (loop for p in (directory (concatenate 'string (string-right-trim "/" dir) "/*" ext) :resolve-symlinks nil)
              for f = (sb-ext:native-namestring p)
              unless (or (char= (char f (1- (length f))) #\/) (char= (char (file-namestring* f) 0) #\.)) collect f)
        #'string<))
(defun file-namestring* (f) (subseq f (1+ (or (position #\/ f :from-end t) -1))))
(defun dir-of (f) (subseq f 0 (1+ (or (position #\/ f :from-end t) -1))))
(defun dir-p (d) (let ((p (probe-file (sb-ext:parse-native-namestring (concatenate 'string (string-right-trim "/" d) "/") nil *default-pathname-defaults* :as-directory t)))) (and p (null (pathname-name p)))))
(defun lines-file (u) (or (fourth u) 1))

(defun check-c-shims (dir)
  (let ((cs (files-in dir ".c")))
    (cond ((null cs))
          ((and *triple* (notany #'dir-p (list (format nil "/usr/~a" *triple*) (format nil "/usr/local/~a" *triple*))))
           (report (format nil "cross-compiling for ~a requires --sysroot=<path>" *triple*) '#%c))
          (t (loop for c in cs for i from 0
                   do (let* ((name (file-namestring* c)) (obj (format nil "~a/main-~a.shim.~d.o" (or *output* ".") (subseq name 0 (- (length name) 2)) i)))
                        (if (>= (length obj) 4096) (report "output path for C shim object is too long" '#%c)
                            (let ((u (c-undeclared c)))
                              (when u (let-gamma ((#%file c) (#%line (first u))) (report (format nil "use of undeclared identifier '~a'" (second u)) '#%c)))))))))))

(defun find-package-dir (name from)
  "Where a use of package NAME in a file of the directory FROM finds it:
as .packages says, there, then in the standard library, then on PONYPATH."
  (or (cdr (assoc name *magic-paths* :test #'string=))
      (let ((d (find-if #'dir-p (list* (if (prefix-p "/" name) name (format nil "~a/~a" (string-right-trim "/" from) name))
                                       (format nil "~apackages/~a" (namestring *top*) name)
                                       (mapcar (lambda (p) (format nil "~a/~a" (string-right-trim "/" p) name)) cl-shanks::*search-path*)))))
        (and d (tidy d)))))
(defun tidy (dir)
  "The directory DIR's name without . and .., as its package's name."
  (let ((out nil))
    (dolist (p (split-string dir "/")) (cond ((member p '("" ".") :test #'string=)) ((and (string= p "..") out) (pop out)) (t (push p out))))
    (format nil "/~{~a~^/~}" (reverse out))))
(defun package-uses (m) (loop for u in (module-uses m) for n = (first u)
                              for name = (if (prefix-p "package:" n) (subseq n 8) n)
                              unless (find #\: name) collect (cons name u)))

(defun package-dirs (m)
  "(NAME DIR ALIAS) for each package M uses.  A package is known by its directory."
  (loop for (name . u) in (package-uses m)
        collect (list name (find-package-dir name (dir-of (or (module-file m) ""))) (second u))))

(defun check-packages-used (m c-directives)
  (dolist (x (package-uses m))
    (destructuring-bind (name . u) x
      (let ((dir (or (cdr (assoc name *magic-paths* :test #'string=))
                     (and (module-file m) (prefix-p "/" (module-file m)) (find-package-dir name (dir-of (module-file m)))))))
        (when (and dir (dir-p dir))
          (let-gamma ((#%line (lines-file u)))
            (let ((problem (cond ((null (files-in dir ".pony")) (format nil "no Pony source files in module '~a'" (string-right-trim "/" dir)))
                                 ((and *safe-packages* (not (member name *safe-packages* :test #'string=)) (files-in dir ".c"))
                                  "this module isn't allowed to do C FFI, so its C source files can't be compiled as shims"))))
              (if problem (progn (report problem '#%package) (report (format nil "can't load module '~a'" name) '#%package))
                  (check-c-shims dir))))))))
  (let ((d (find-if (lambda (u) (or (prefix-p "cdefine:" (first u)) (prefix-p "cincludedir:" (first u)))) (module-uses m)))
        (dir (and (module-file m) (prefix-p "/" (module-file m)) (dir-of (module-file m)))))
    (when (and d (not (member (or dir (module-file m)) c-directives :test #'equal)) (not (and dir (dir-p dir) (files-in dir ".c"))))
      (push (or dir (module-file m)) c-directives)
      (let-gamma ((#%line (lines-file d))) (report "cdefine:/cincludedir: in a module with no C source files" '#%c))))
  c-directives)

;;; Programs

(defun reported-errors (errors &optional (limit (car (last *passes*))))
  "Those of ERRORS, in the order found, that ponyc would report, stopping
after the pass LIMIT: its passes run in order, each only if those before
it found nothing."
  (let* ((n (pass-index limit)) (es (remove-if (lambda (e) (> (pass-index (flaw-pass e)) n)) errors)))
    (when es
      (let ((first (reduce #'min es :key (lambda (e) (pass-index (flaw-pass e))))))
        (setf es (remove first es :key (lambda (e) (pass-index (flaw-pass e))) :test-not #'=))))
    ;; Unspecified: the same type not found twice on a line is said once.
    (let ((seen nil))
      (setf es (remove-if (lambda (e) (and (prefix-p "can't find definition of '" (flaw-text e)) (or (member e seen :test #'equal) (progn (push e seen) nil)))) es)))
    (stable-sort es #'< :key #'flaw-line)))

(defun note-canonical-names ()
  "Entities of one name in two packages get names of their own, alike when printed."
  (let ((by-name (make-hash-table :test 'eq)))
    (maphash (lambda (pkg own) (unless (equal pkg "builtin") (maphash (lambda (x e) (push e (gethash x by-name))) own))) *by-package*)
    (maphash (lambda (x es) (when (cdr es) (dolist (e es) (let ((s (make-symbol (symbol-name x)))) (setf (gethash e *canonical*) s (gethash s *by-canonical*) e)))))
             by-name)))

(defun check-modules (modules library)
  "All the errors, in the order found, in MODULES, with LIBRARY's types also in scope."
  (let ((*entities* (make-hash-table :test 'eq)) (*by-package* (make-hash-table :test 'equal)) (*file-uses* (make-hash-table :test 'equal))
        (*canonical* (make-hash-table :test 'eq)) (*by-canonical* (make-hash-table :test 'eq)) (*declarations* (make-hash-table :test 'equal))
        (*targets* (make-hash-table :test 'eq)) (*sendable-args* (make-hash-table :test 'eq)) (*path-keys* (make-hash-table :test 'equal)) (*scopes* nil)
        (c-directives nil))
    (let-gamma ((#%errors nil) (#%ffi-functions nil) (#%tparams nil) (#%uses-value t) (#%loop-value-used t) (#%recover 0) (#%error-count 0) (#%line 1))
      (dolist (m (append modules library))
        (dolist (d (module-ffi m)) (push d (gethash (cons (fifth d) (first d)) *declarations*)))
        (setf (gethash (module-file m) *file-uses*) (loop for (name pkg-dir alias) in (package-dirs m) do (progn name) collect (cons alias (or pkg-dir name))))
        (dolist (e (module-entities m))
          (unless (gethash (ent-name e) *entities*) (setf (gethash (ent-name e) *entities*) e))
          (let ((own (or (gethash (ent-package e) *by-package*) (setf (gethash (ent-package e) *by-package*) (make-hash-table :test 'eq)))))
            (unless (gethash (ent-name e) own) (setf (gethash (ent-name e) own) e)))))
      (note-canonical-names)
      (dolist (m modules)
        (let-gamma ((#%file (module-file m)) (#%line 1))
          (dolist (u (module-uses m))
            (check-use (first u) (second u) (third u))
            (when (third u) (let-gamma ((#%line (fourth u))) (|J/use-guard| (third u)))))
          (loop for (line text) in (module-errors m) do (let-gamma ((#%line line)) (report text '#%syntax)))
          (setf c-directives (check-packages-used m c-directives))
          (dolist (d (module-ffi m)) (let-gamma ((#%line (or (sixth d) (gamma #%line)))) (|J/ffi-declaration| d)))
          (dolist (u (module-uses m))
            (when (second u)
              (let ((alias (name-of (second u))))
                (let-gamma ((#%line (lines-file u))) (|J/id-ok| alias "module" '(#%lower #%underscore)) (|J/name-ok| alias)))))
          (dolist (e (module-entities m)) (check-entity e))))
      ;; What each call calls is known now, for ponyc's later passes.
      (dolist (m modules)
        (let-gamma ((#%file (module-file m)))
          (dolist (e (module-entities m))
            (flet ((with-method (f thunk) (let-gamma ((#%entity e) (#%package (ent-package e)) (#%method f) (#%line (or (meth-line f) (ent-line e) (gamma #%line)))) (funcall thunk))))
              (let ((main (and (eq (ent-kind e) '#%actor) (eq (ent-name e) '#%Main))))
                (when (and main (|OP/entity| '#%Env))
                  (let* ((added (default-ctor e)) (f (or (find '#%create (ent-methods e) :key #'meth-name) added)))
                    (when f (with-method f (lambda () (|J/main-create| f (and (eq f added) t)))))))
                (when (member (ent-kind e) '(#%class #%actor #%struct #%primitive))
                  (dolist (f (ent-methods e))
                    (when (and (eq (meth-name f) '#%_final) (eq (meth-kind f) '#%fun)) (with-method f (lambda () (|J/finaliser| f))))
                    (when (and main (eq (meth-name f) '#%runtime_override_defaults)) (with-method f (lambda () (|J/runtime-override| f)))))))))))
      (reverse (gamma #%errors)))))

;;; Files

(defvar *library-modules* (make-hash-table :test 'equal) "The standard library's modules parsed, by file.")
(defun library-dir-p (dir) (prefix-p (format nil "~apackages/" (namestring *top*)) dir))
(defun tests-p (m) (find "pony_test" (module-uses m) :key #'first :test #'string=))
(defun library-package (dir package)
  "The modules of a package of the standard library, but for its own tests."
  (remove-if (lambda (m) (and (not (eql (search "/pony_test" dir :from-end t) (- (length dir) 10))) (tests-p m)))
             (loop for f in (files-in dir ".pony")
                   for m = (or (gethash f *library-modules*) (setf (gethash f *library-modules*) (values (parse-module (read-octets f) f package))))
                   when m collect m)))
(defvar *builtin* nil)
(defun builtin-modules () (or *builtin* (setf *builtin* (library-package (format nil "~apackages/builtin" (namestring *top*)) "builtin"))))

(defun load-packages (modules dir)
  "The modules of the packages MODULES, of the package in DIR, use, and
those they use: the program's own, and the standard library's; and what
is wrong with the syntax of the program's own."
  (let ((seen (list (tidy dir))) (own nil) (library nil) (syntax nil) (queue modules))
    (loop while queue
          do (loop for (nil d) in (package-dirs (pop queue))
                   do (when (and d (not (member d seen :test #'string=)))
                        (push d seen)
                        (if (library-dir-p d)
                            (let ((ms (library-package d d))) (setf library (append library ms) queue (append queue ms)))
                            (multiple-value-bind (ms errors) (parse-package (files-in d ".pony") d)
                              (setf own (append own ms) queue (append queue ms) syntax (append syntax errors)))))))
    (values own library syntax)))
(defun parse-package (files package)
  (let ((modules nil) (syntax nil))
    (dolist (f files (values (nreverse modules) syntax))
      (multiple-value-bind (m errors) (parse-module (read-octets f) f package)
        (if errors (setf syntax (append syntax (syntax-pass-errors m errors f (builtin-modules)))) (push m modules))))))

(defun syntax-pass-errors (module errors file library)
  "The errors of a file whose tree has some of ponyc's syntax pass's: with
those of that pass that the rules find in what was made of it."
  (let ((found (and module (ignore-errors (remove '#%syntax (check-modules (list module) library) :key #'flaw-pass :test-not #'eq)))))
    (stable-sort (append (mapcar (lambda (e) (make-flaw :file file :line (flaw-line e) :text (flaw-text e) :pass '#%syntax)) found)
                         (loop for (line text) in errors collect (make-flaw :file file :line line :text text :pass '#%syntax)))
                 #'< :key #'flaw-line)))

(defun check-program (path)
  "The errors in the program at PATH, a directory or a file: in each of its
own packages.  The standard library's are only read."
  (let* ((dirp (dir-p path)) (dir (if dirp path (dir-of path))))
    (multiple-value-bind (main syntax) (parse-package (if dirp (files-in path ".pony") (list path)) "$main")
      (multiple-value-bind (own library more) (load-packages main dir)
        (or syntax more (reported-errors (check-modules (append main own) (append (builtin-modules) library))))))))

;;; The conformance suite

(defun case-errors (dir pass library fixture)
  "The errors ponyc's test of the program in DIR would see, running to PASS."
  (let* ((main (concatenate 'string dir "/main.pony")) (src (read-octets main))
         (*magic-paths* (loop for (k name path) in fixture when (sym-is k "magic") collect (cons name (format nil "~a/~a" dir path))))
         (*safe-packages* (and (assoc '#%safe fixture) '("builtin"))) (*output* (second (assoc '#%output fixture))) (*triple* (second (assoc '#%triple fixture)))
         ;; How ponyc's UseTest sets up its handler for the test: scheme.
         (*test-use* (let* ((s (octets-string src)) (k "// ponyc test use handler: alias ") (i (search k s)))
                       (and i (let ((l (split-string (subseq s (+ i (length k)) (position #\Newline s :start i)) " ")))
                                (mapcar (lambda (n) (string= (nth n l) "true")) '(0 2 4)))))))
    (multiple-value-bind (m errors) (parse-module src "main.pony" "$main")
      (if errors
          (syntax-pass-errors m errors "main.pony" library)
          (reported-errors
           (check-modules (cons m (and *magic-paths* (values (load-packages (list m) dir)))) library)
           pass)))))

(defun as-expected-p (expect found)
  "Whether the messages FOUND, of errors (LINE . MESSAGE), are what the manifest's EXPECT says of ponyc's."
  (flet ((within (a b) (search a b)))
    (cond ((sym-is expect "accept") (null found)) ((sym-is expect "reject") (and found t))
          ((sym-is (car expect) "errors") (and (= (length found) (length (cdr expect))) (every #'within (cdr expect) (mapcar #'cdr found))))
          ((sym-is (car expect) "first-error") (and found (eql (second expect) (car (first found))) (within (third expect) (cdr (first found))))))))

(defun run-conformance (dir out)
  "Write to OUT each case of the conformance suite in DIR and its errors;
print how many aren't what ponyc does, and which."
  (let ((small (mapcar (lambda (f) (parse-module (read-octets f) f "builtin")) (files-in (format nil "~a/conformance/small/builtin" dir) ".pony")))
        (wrong nil) (n 0))
    (with-open-file (o out :direction :output :if-exists :supersede :external-format :utf-8)
      (dolist (c (read-rules (format nil "~a/pony-0.78.2.conformance" dir)))
        (when (sym-is (car c) "case")
          (flet ((part (k) (cdr (assoc k (cddr c)))))
            (format o "~a~%" (second c))
            (let ((found (handler-case (case-errors (format nil "~a/conformance/~a" dir (second c)) (car (part '#%pass))
                                                    (if (eq (car (part '#%builtin)) '#%real) (builtin-modules) small) (part '#%fixture))
                           (error (e) (list (make-flaw :line 0 :text (substitute #\Space #\Newline (format nil "CRASH ~a" e))))))))
              (dolist (e found) (format o "  ~a: ~a~%" (flaw-line e) (flaw-text e)))
              (incf n)
              (unless (as-expected-p (car (part '#%expect)) (mapcar (lambda (e) (cons (flaw-line e) (flaw-text e))) found)) (push (second c) wrong)))))))
    (format t "~d cases, ~d not as ponyc:~{ ~a~}~%" n (length wrong) (nreverse wrong))))
