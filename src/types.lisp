;;;; types.lisp --- Packages, entities, and types.
;;;;
;;;; Every type is interned, so types are compared with EQ.  Reference
;;;; capabilities are parsed and dropped: they have no run-time
;;;; representation, and the programs run are taken to be valid Pony
;;;; (Shanks's --check, or ponyc, says whether they are).  Generics are
;;;; instantiated ("reified", as ponyc says): by the time a method is
;;;; compiled its type parameters are bound to types.

(in-package :cl-shanks)

(define-condition pony-compile-error (error)
  ((file :initarg :file :initform nil :accessor err-file)
   (line :initarg :line :initform nil :accessor err-line*)
   (text :initarg :text :reader err-text))
  (:report (lambda (c s)
             (format s "~@[~a:~]~@[~d: ~]~a" (err-file c) (err-line* c) (err-text c)))))

(defun cfail (fmt &rest args)
  (error 'pony-compile-error :text (apply #'format nil fmt args)))

(defmacro id (string) `(load-time-value (intern ,string :cl-shanks.id)))
(defun mkid (string) (intern string :cl-shanks.id))

;;; Packages, modules, entities, methods

(defstruct pkg path name (types (make-hash-table :test 'eq)) (loaded nil)
  (ffi (make-hash-table :test 'equal)))
(defstruct (module (:conc-name mod-) (:constructor make-mod)) pkg file (uses nil) (aliases nil))
(defstruct (ent (:print-function (lambda (e s d) (declare (ignore d)) (format s "#<ent ~a>" (ent-name e)))))
  name kind mod tparams provides (fields nil) (methods (make-hash-table :test 'eq))
  (method-list nil) (insts nil)
  (tenv nil)                   ; for lambdas and object literals: the types around them
  (num nil)                    ; a number's kind: :u8 ... :f64, :bool, :ptr
  body)                        ; an alias's type
(defstruct fld name type init)
(defstruct (mn (:print-function (lambda (e s d) (declare (ignore d)) (format s "#<mn ~a>" (mn-name e)))))
  name kind tparams params ret guard partial body ent line (weight nil) (native nil))

(defvar *packages* (make-hash-table :test 'equal) "Loaded packages by directory.")
(defvar *builtin* nil "The builtin package.")
(defvar *mod* nil "The module names are being resolved in.")
(defvar *tenv* nil "Type parameters in scope: an alist from name to type.")

(defun none-p (n) (or (null n) (eq (pn-id n) 'tk_none)))
(defun opt (n) (if (none-p n) nil n))
(defun opt-kids (n) (if (none-p n) nil (pn-kids n)))

(defun make-pony-method (node ent)
  ;; (cap name typeparams params result guard question body docstring)
  (destructuring-bind (cap name tps params ret guard partial body &optional doc) (pn-kids node)
    (declare (ignore cap))
    ;; A docstring first in the body is a statement of no effect; drop it.
    (setf doc (opt doc))
    (make-mn :name (pn-value name)
             :kind (ecase (pn-id node) (tk_fun :fun) (tk_new :new) (tk_be :be))
             :tparams (opt-kids tps)
             :params (loop for p in (opt-kids params)
                           unless (eq (pn-id p) 'tk_ellipsis)
                             collect (list (pn-value (kid p 0)) (kid p 1) (opt (kid p 2))))
             :ret (opt ret) :guard (opt guard) :partial (and (opt partial) t)
             :body (strip-docstring (opt body)) :ent ent :line (pn-line node))))

(defun strip-docstring (body)
  (if (and body (eq (pn-id body) 'tk_seq) (eq (pn-id (first (pn-kids body))) 'tk_string)
           (rest (pn-kids body)))
      (make-pn 'tk_seq nil (pn-line body) (rest (pn-kids body)))
      body))

(defun add-members (ent members)
  (dolist (m (opt-kids members))
    (case (pn-id m)
      ((tk_fvar tk_flet tk_embed)
       (push (make-fld :name (pn-value (kid m 0)) :type (kid m 1) :init (opt (kid m 2))) (ent-fields ent)))
      (t (let ((x (make-pony-method m ent)))
           (push x (ent-method-list ent))
           (setf (gethash (mn-name x) (ent-methods ent))
                 (append (gethash (mn-name x) (ent-methods ent)) (list x)))))))
  (setf (ent-fields ent) (nreverse (ent-fields ent))
        (ent-method-list ent) (nreverse (ent-method-list ent))))

(defparameter *entity-kinds*
  '((tk_class . :class) (tk_actor . :actor) (tk_primitive . :primitive) (tk_struct . :class)
    (tk_trait . :trait) (tk_interface . :interface) (tk_type . :alias)))

(defun add-entity (node mod)
  ;; (name typeparams cap provides members at docstring)
  (destructuring-bind (name tps cap provides members &rest r) (pn-kids node)
    (declare (ignore cap r))
    (let* ((kind (cdr (assoc (pn-id node) *entity-kinds*)))
           (e (make-ent :name (pn-value name) :kind kind :mod mod :tparams (opt-kids tps))))
      (let ((p (and (opt provides) (kid provides 0))))
        (if (eq kind :alias) (setf (ent-body e) p) (setf (ent-provides e) p)))
      (add-members e members)
      (when (gethash (ent-name e) (pkg-types (mod-pkg mod)))
        (error 'pony-compile-error :file (mod-file mod) :line (pn-line node)
                                   :text (format nil "can't reuse name '~a'" (ent-name e))))
      (setf (gethash (ent-name e) (pkg-types (mod-pkg mod))) e))))

;;; Types

(defvar *type-count* 0)
(declaim (type fixnum *type-count*))
(defstruct ty (id (incf *type-count*) :type fixnum))
(defstruct (nom (:include ty)) ent args desc (tenv :unset) (found (make-hash-table :test 'eq))
  (minsts nil) (fldtab :unset) (provs :unset))
(defstruct (uni (:include ty)) members)
(defstruct (isec (:include ty)) members)
(defstruct (tup (:include ty)) elems)
(defstruct (never (:include ty)))
(defglob +never+ (make-never))

(defmethod print-object ((x ty) s) (write-string (tyname x) s))

(defun tyname (x)
  (etypecase x
    (nom (format nil "~a~@[[~{~a~^, ~}]~]" (ent-name (nom-ent x)) (mapcar #'tyname (nom-args x))))
    (uni (format nil "(~{~a~^ | ~})" (mapcar #'tyname (uni-members x))))
    (isec (format nil "(~{~a~^ & ~})" (mapcar #'tyname (isec-members x))))
    (tup (format nil "(~{~a~^, ~})" (mapcar #'tyname (tup-elems x))))
    (never "never")
    (symbol (format nil "~(~s~)" x))))

(defvar *composites* (make-hash-table :test 'equal))

(defun intern-composite (tag members make)
  (let ((key (cons tag (mapcar #'ty-id members))))
    (or (gethash key *composites*)
        (setf (gethash key *composites*) (funcall make members)))))

(defun nominal (ent &optional args)
  (or (loop for n in (ent-insts ent)
            when (let ((a args) (b (nom-args n)))
                   (loop (cond ((null a) (return (null b))) ((null b) (return nil))
                               ((eq (pop a) (pop b))) (t (return nil)))))
              return n)
      (let ((n (make-nom :ent ent :args args)))
        (push n (ent-insts ent))
        n)))

(defun union-of (types)
  (let ((ms nil))
    (labels ((add (x) (cond ((uni-p x) (mapc #'add (uni-members x)))
                            ((never-p x))
                            (t (pushnew x ms :test #'eq)))))
      (mapc #'add types))
    (cond ((null ms) +never+)
          ((null (cdr ms)) (car ms))
          (t (intern-composite :uni (sort ms #'< :key #'ty-id) (lambda (m) (make-uni :members m)))))))

(defun isect-of (types)
  (let ((ms nil))
    (labels ((add (x) (if (isec-p x) (mapc #'add (isec-members x)) (pushnew x ms :test #'eq))))
      (mapc #'add types))
    (if (null (cdr ms)) (car ms)
        (intern-composite :isec (nreverse ms) (lambda (m) (make-isec :members m))))))

(defun tuple-of (types) (intern-composite :tup types (lambda (m) (make-tup :elems m))))

(defun members-of (x) (if (uni-p x) (uni-members x) (list x)))

;;; Names

(defun lookup-type (name)
  "The entity NAME stands for in the module *MOD*."
  (or (gethash name (pkg-types (mod-pkg *mod*)))
      (loop for p in (mod-uses *mod*) thereis (gethash name (pkg-types p)))
      (gethash name (pkg-types *builtin*))
      ;; As Shanks: a program may use collections without saying so.
      (and (not (pkg-loaded (mod-pkg *mod*)))
           (loop for p being the hash-values of *packages*
                 thereis (and (pkg-loaded p) (search "/packages/collections/" (pkg-path p))
                              (gethash name (pkg-types p)))))))

(defun builtin-ent (name) (gethash (mkid name) (pkg-types *builtin*)))
(defun builtin-type (name &rest args) (nominal (builtin-ent name) args))

(defmacro bt (name)
  "The builtin type NAME, looked up once."
  `(let ((c (load-time-value (list nil))))
     (or (car c) (setf (car c) (builtin-type ,name)))))

(defun bind-targs (tparams args mod tenv)
  "The environment binding TPARAMS to ARGS, or to their defaults."
  (let ((env tenv))
    (loop for p in tparams for name = (pn-value (kid p 0))
          do (push (cons name
                         (cond (args (pop args))
                               ((opt (kid p 2))
                                (let ((*mod* mod) (*tenv* env)) (rt (kid p 2))))
                               (t (cfail "not enough type arguments: ~a" name))))
                   env))
    env))

(defun targ-list (tparams args mod tenv)
  (let ((env (bind-targs tparams args mod tenv)))
    (loop for p in tparams collect (cdr (assoc (pn-value (kid p 0)) env)))))

(defun instantiate (ent args)
  "The type ENT[ARGS]; an alias is written out."
  (if (eq (ent-kind ent) :alias)
      (let* ((*tenv* (bind-targs (ent-tparams ent) args (ent-mod ent) nil)) (*mod* (ent-mod ent)))
        (rt (ent-body ent)))
      (nominal ent (if (ent-tparams ent)
                       (targ-list (ent-tparams ent) args (ent-mod ent) (ent-tenv ent))
                       nil))))

(defvar *lambda-types* (make-hash-table :test 'equal))

(defun rt (node)
  "The type the NODE says, in *MOD* and *TENV*."
  (if (ty-p node) node
      (ecase (pn-id node)
        (tk_nominal
         (destructuring-bind (pkg name targs &rest r) (pn-kids node)
           (declare (ignore r))
           (let* ((n (pn-value name)) (b (and (none-p pkg) (assoc n *tenv*))))
             (if b (cdr b)
                 (let ((ent (if (none-p pkg) (lookup-type n)
                                (let ((p (cdr (assoc (pn-value pkg) (mod-aliases *mod*)))))
                                  (and p (gethash n (pkg-types p)))))))
                   (unless ent
                     (error 'pony-compile-error :file (mod-file *mod*) :line (pn-line node)
                                                :text (format nil "can't find declaration of '~a'" n)))
                   (instantiate ent (mapcar #'rt (opt-kids targs))))))))
        (tk_uniontype (union-of (mapcar #'rt (pn-kids node))))
        (tk_isecttype (isect-of (mapcar #'rt (pn-kids node))))
        (tk_tupletype (tuple-of (mapcar #'rt (pn-kids node))))
        (tk_arrow (rt (kid node 1)))
        (tk_thistype (bt "Any"))
        ((tk_lambdatype tk_barelambdatype)
         (destructuring-bind (cap name tps params ret partial &rest r) (pn-kids node)
           (declare (ignore cap r))
           (let ((name (if (none-p name) (id "apply") (pn-value name))))
             (if (opt tps)
                 ;; A generic lambda type: its own interface.
                 (let ((e (make-ent :name (mkid "lambda-type") :kind :interface :mod *mod* :tenv *tenv*)))
                   (add-lambda-method e name (opt-kids tps) (opt-kids params) (opt ret) (opt partial))
                   (nominal e))
                 (let* ((ps (mapcar #'rt (opt-kids params))) (r (if (opt ret) (rt ret) (bt "None")))
                        (key (list* name (and (opt partial) t) (ty-id r) (mapcar #'ty-id ps))))
                   (or (gethash key *lambda-types*)
                       (setf (gethash key *lambda-types*)
                             (let ((e (make-ent :name (mkid (format nil "{(~{~a~^, ~}): ~a}" (mapcar #'tyname ps) (tyname r)))
                                                :kind :interface :mod *mod*)))
                               (add-lambda-method e name nil ps r (opt partial))
                               (nominal e)))))))))
        ((tk_iso tk_trn tk_ref tk_val tk_box tk_tag tk_cap_read tk_cap_send tk_cap_share
          tk_cap_alias tk_cap_any)
         (bt "Any"))
        (tk_valueformalarg (cfail "value type arguments aren't supported")))))

(defun add-lambda-method (e name tps params ret partial)
  (let ((m (make-mn :name name :kind :fun :tparams tps :ent e :ret ret :partial (and partial t)
                    :params (loop for p in params for i from 0
                                  collect (list (mkid (format nil "$~d" i)) p nil)))))
    (push m (ent-method-list e))
    (setf (gethash name (ent-methods e)) (list m))))

(defun env-of (nom)
  "The type parameters of NOM's entity, bound to its arguments."
  (if (eq (nom-tenv nom) :unset)
      (setf (nom-tenv nom)
            (append (loop for p in (ent-tparams (nom-ent nom)) for a in (nom-args nom)
                          collect (cons (pn-value (kid p 0)) a))
                    (ent-tenv (nom-ent nom))))
      (nom-tenv nom)))

(defmacro in-nom ((nom) &body body)
  `(let* ((n% ,nom) (*tenv* (env-of n%)) (*mod* (ent-mod (nom-ent n%)))) ,@body))

(defun provided (nom)
  "The types NOM says it provides."
  (if (eq (nom-provs nom) :unset)
      (setf (nom-provs nom)
            (let ((p (ent-provides (nom-ent nom))))
              (append
               (and p (let ((x (in-nom (nom) (rt p))))
                        (if (isec-p x) (isec-members x) (list x))))
               ;; Everything provides Any, whose method set is empty.
               nil)))
      (nom-provs nom)))

(defun find-method* (nom name)
  "The methods NAME of NOM, own or inherited: a list of (MN . OWNER)."
  (multiple-value-bind (v found) (gethash name (nom-found nom))
    (if found v
        (setf (gethash name (nom-found nom))
              (or (let ((own (gethash name (ent-methods (nom-ent nom)))))
                    (and own (or (every #'mn-body own) (eq (ent-kind (nom-ent nom)) :interface)
                                 (null (provided nom)))
                         (mapcar (lambda (m) (cons m nom)) own)))
                  (let ((abstract (mapcar (lambda (m) (cons m nom))
                                          (gethash name (ent-methods (nom-ent nom))))))
                    (dolist (p (provided nom) abstract)
                      (when (nom-p p)
                        (let ((f (find-method* p name)))
                          (cond ((and f (mn-body (car (first f)))) (return f))
                                ((and f (null abstract)) (setf abstract f))))))))))))

(defun method-names (nom)
  (let ((names nil))
    (labels ((walk (n)
               (dolist (m (ent-method-list (nom-ent n))) (pushnew (mn-name m) names))
               (dolist (p (provided n)) (when (nom-p p) (walk p)))))
      (walk nom))
    names))

;;; Subtyping

(defvar *sub-cache* (make-hash-table :test 'eql))

(defun sub (a b)
  "Is A a subtype of B?  (Capabilities aside.)"
  (or (eq a b)
      (never-p a)
      (let ((key (logior (ash (ty-id a) 31) (ty-id b))))
        (multiple-value-bind (v found) (gethash key *sub-cache*)
          (if found v
              (progn
                ;; Met again while being proved, it holds.
                (setf (gethash key *sub-cache*) t)
                (setf (gethash key *sub-cache*) (and (sub-1 a b) t))))))))

(defun sub-1 (a b)
  (cond
    ((uni-p a) (every (lambda (x) (sub x b)) (uni-members a)))
    ((isec-p b) (every (lambda (x) (sub a x)) (isec-members b)))
    ((uni-p b) (some (lambda (x) (sub a x)) (uni-members b)))
    ((isec-p a) (some (lambda (x) (sub x b)) (isec-members a)))
    ((tup-p a) (and (tup-p b) (= (length (tup-elems a)) (length (tup-elems b)))
                    (every #'sub (tup-elems a) (tup-elems b))))
    ((not (and (nom-p a) (nom-p b))) nil)
    ((eq (ent-num (nom-ent a)) :ptr) nil)
    (t (case (ent-kind (nom-ent b))
         (:trait (provides-p a b))
         (:interface (or (provides-p a b) (structural-p a b)))
         (t nil)))))

(defun provides-p (a b)
  (or (eq a b) (some (lambda (p) (and (nom-p p) (provides-p p b))) (provided a))))

(defun signature (mn owner &optional targs)
  "The types of MN's parameters, and its result type."
  (let* ((*mod* (ent-mod (nom-ent owner)))
         (*tenv* (if (mn-tparams mn) (bind-targs (mn-tparams mn) targs *mod* (env-of owner)) (env-of owner))))
    (values (mapcar (lambda (p) (rt (second p))) (mn-params mn))
            (cond ((eq (mn-kind mn) :be) (bt "None")) ((mn-ret mn) (rt (mn-ret mn))) (t (bt "None"))))))

(defun structural-p (a b)
  (every
   (lambda (name)
     (let ((wants (find-method* b name)) (haves (find-method* a name)))
       (and haves
            (let ((w (car wants)))
              (some
               (lambda (h)
                 (and (= (length (mn-params (car h))) (length (mn-params (car w))))
                      (= (length (mn-tparams (car h))) (length (mn-tparams (car w))))
                      (or (not (mn-partial (car h))) (mn-partial (car w)))
                      (eq (eq (mn-kind (car h)) :new) (eq (mn-kind (car w)) :new))
                      ;; An actor's behaviour isn't something to call for a result.
                      (or (mn-tparams (car h))
                          (multiple-value-bind (hp hr) (signature (car h) (cdr h))
                            (multiple-value-bind (wp wr) (signature (car w) (cdr w))
                              (and (every #'sub wp hp)
                                   (or (eq (mn-kind (car h)) :new) (sub hr wr))))))))
               haves)))))
   (method-names b)))

(defun guard-holds (g)
  "Does the iftype guard G hold in *TENV*?"
  (ecase (pn-id g)
    (tk_iftypeguard (sub (rt (kid g 0)) (rt (kid g 1))))
    (tk_iftypeguard_and (every #'guard-holds (pn-kids g)))
    (tk_iftypeguard_or (some #'guard-holds (pn-kids g)))))

(defun pick-method (candidates targs)
  "Of a method and its iftype specialisations, the one to call: the first
whose guard holds, else the one without a guard."
  (if (null (cdr candidates)) (first candidates)
      (or (find-if (lambda (c)
                     (and (mn-guard (car c))
                          (let* ((*mod* (ent-mod (nom-ent (cdr c))))
                                 (*tenv* (bind-targs (mn-tparams (car c)) targs *mod* (env-of (cdr c)))))
                            (guard-holds (mn-guard (car c))))))
                   candidates)
          (find-if-not (lambda (c) (mn-guard (car c))) candidates)
          (first candidates))))

(defun field-table (nom)
  "NOM's fields: a list of (NAME INDEX TYPE FLD), INDEX in its vector."
  (if (eq (nom-fldtab nom) :unset)
      (setf (nom-fldtab nom)
            (in-nom (nom)
              (loop for f in (ent-fields (nom-ent nom)) for i from 1
                    collect (list (fld-name f) i (rt (fld-type f)) f))))
      (nom-fldtab nom)))

(defun concrete-p (nom)
  (and (nom-p nom) (member (ent-kind (nom-ent nom)) '(:class :actor :primitive))))

;;; Loading packages

(defvar *search-path* nil "Directories packages are looked for in.")

(defun dir-exists (path) (and (probe-file path) (let ((p (probe-file path))) (null (pathname-name p)))))
(defun as-dir (s) (if (and (plusp (length s)) (char= (char s (1- (length s))) #\/)) s (concatenate 'string s "/")))

(defun native (s) (sb-ext:parse-native-namestring s))
(defun pony-files (dir)
  (let ((out nil))
    (sb-impl::map-directory
     (lambda (p) (let ((s (sb-ext:native-namestring p)))
                   (when (and (> (length s) 5) (string= ".pony" s :start2 (- (length s) 5))
                              (char/= #\. (char s (1+ (position #\/ s :from-end t)))))
                     (push s out))))
     (native dir) :directories nil)
    (sort out #'string<)))

(defun real-dir (path)
  (let ((p (probe-file (native path)))) (and p (as-dir (sb-ext:native-namestring p)))))

(defun find-package-dir (name from)
  (dolist (d (cons from *search-path*))
    (let ((r (ignore-errors (real-dir (concatenate 'string (as-dir d) name)))))
      (when (and r (null (pathname-name (native r))) (ignore-errors (pony-files r))) (return r)))))

(defun package-sources (dir)
  "A package's files, without its tests (_test.pony, _test_*.pony), as Shanks."
  (let ((files (pony-files dir)))
    (if (search "/pony_test/" dir) files
        (remove-if (lambda (f) (let ((b (subseq f (1+ (position #\/ f :from-end t)))))
                                 (or (string= b "_test.pony")
                                     (and (> (length b) 6) (string= "_test_" b :end2 6)))))
                   files))))

(defun ifdef-flag (name)
  (and (member name '("linux" "posix" "x86" "lp64" "littleendian" "native128") :test #'string=) t))

(defun ifdef-holds (n)
  "Evaluate an ifdef condition."
  (ecase (pn-id n)
    ((tk_reference) (ifdef-flag (symbol-name (pn-value (kid n 0)))))
    (tk_string (ifdef-flag (octets-string (pn-value n))))
    (tk_not (not (ifdef-holds (kid n 0))))
    (tk_and (and (ifdef-holds (kid n 0)) (ifdef-holds (kid n 1))))
    (tk_or (or (ifdef-holds (kid n 0)) (ifdef-holds (kid n 1))))
    (tk_seq (ifdef-holds (kid n 0)))))

(defun load-module (file pkg dir &optional (src (read-octets (native file))))
  (let* ((ast (parse-octets src file)) (mod (make-mod :pkg pkg :file file)))
    (dolist (n (pn-kids ast))
      (case (pn-id n)
        (tk_use
         (destructuring-bind (alias spec cond) (pn-kids n)
           (when (or (none-p cond) (ifdef-holds cond))
             (if (eq (pn-id spec) 'tk_ffidecl)
                 (let ((name (pn-value (kid spec 0))))
                   (setf (gethash (if (symbolp name) (symbol-name name) (octets-string name)) (pkg-ffi pkg)) spec))
                 (let ((path (octets-string (pn-value spec))))
                   (unless (find #\: path)
                     (let ((p (load-package path dir)))
                       (if (none-p alias) (push p (mod-uses mod))
                           (push (cons (pn-value alias) p) (mod-aliases mod))))))))))
        (tk_string nil)
        (t (add-entity n mod))))
    (setf (mod-uses mod) (nreverse (mod-uses mod)))
    mod))

(defun load-dir (dir)
  (or (gethash dir *packages*)
      (let ((p (make-pkg :path dir :name dir)))
        (setf (gethash dir *packages*) p)
        (dolist (f (package-sources dir)) (load-module f p dir))
        p)))

(defun load-package (name from)
  (let ((dir (find-package-dir name from)))
    (unless dir (cfail "couldn't locate this path: package \"~a\"" name))
    (load-dir dir)))

(defparameter *numbers*
  ;; kind, name, bits, signed (or :float)
  '((:u8 "U8" 8 nil) (:u16 "U16" 16 nil) (:u32 "U32" 32 nil) (:u64 "U64" 64 nil) (:u128 "U128" 128 nil)
    (:usize "USize" 64 nil) (:ulong "ULong" 64 nil)
    (:i8 "I8" 8 t) (:i16 "I16" 16 t) (:i32 "I32" 32 t) (:i64 "I64" 64 t) (:i128 "I128" 128 t)
    (:isize "ISize" 64 t) (:ilong "ILong" 64 t) (:f32 "F32" 32 :float) (:f64 "F64" 64 :float)))

(defun load-builtin (dir)
  (let ((p (make-pkg :path dir :name dir)))
    (setf *builtin* p (gethash dir *packages*) p)
    (dolist (f (package-sources dir)) (load-module f p dir))
    (loop for (kind name) in *numbers* do (setf (ent-num (builtin-ent name)) kind))
    (setf (ent-num (builtin-ent "Bool")) :bool
          (ent-num (builtin-ent "Pointer")) :ptr
          (ent-num (builtin-ent "NullablePointer")) :ptr)
    p))
