;;;; rules.lisp --- The shared rules, compiled to Lisp.
;;;;
;;;; Reads a rules file in format 4 (spec/rules-format-4.md) when
;;;; cl-shanks is built, and makes each judgment a function of its
;;;; inputs.  It returns NIL if no rule applies, else T and its outputs
;;;; as further values.  Written from the format's description alone;
;;;; what the rules ask of a checker is in host.lisp.

(in-package :cl-shanks.check)

(eval-when (:compile-toplevel :load-toplevel :execute)

;;; Reading.  A symbol of the rules is one of cl-shanks.id, where the
;;; lexer interns Pony's names too, but for nil and t.

(defun rsym (name)
  (cond ((string= name "nil") nil) ((string= name "t") t) (t (values (intern name :cl-shanks.id)))))

(defun read-rules (file)
  "The forms of an s-expression file of spec/."
  (let* ((s (octets-string (read-octets file))) (i 0) (n (length s)))
    (declare (type fixnum i n) (type simple-string s))
    (labels ((space ()
               (loop while (< i n)
                     do (let ((c (char s i)))
                          (cond ((char= c #\;) (setf i (or (position #\Newline s :start i) n)))
                                ((member c '(#\Space #\Tab #\Newline #\Return)) (incf i))
                                (t (return))))))
             (form ()
               (space)
               (when (>= i n) (error "~a ends inside a form" file))
               (case (char s i)
                 (#\( (incf i) (tail))
                 (#\) (error "~a: a ) with nothing open" file))
                 (#\' (incf i) (list (rsym "quote") (form)))
                 (#\" (incf i) (str))
                 (t (atom*))))
             (tail ()
               (let ((out nil))
                 (loop (space)
                       (cond ((char= (char s i) #\)) (incf i) (return (nreverse out)))
                             ((and out (char= (char s i) #\.) (find (char s (1+ i)) '(#\Space #\Newline #\Tab #\()))
                              (incf i)
                              (let ((end (form))) (space) (incf i) (return (nreconc out end))))
                             (t (push (form) out))))))
             (str ()
               (with-output-to-string (o)
                 (loop (let ((c (char s i)))
                         (incf i)
                         (case c
                           (#\" (return))
                           (#\\ (let ((d (char s i))) (incf i)
                                  (write-char (case d (#\n #\Newline) (#\t #\Tab) (t d)) o)))
                           (t (write-char c o)))))))
             (atom* ()
               (let* ((e (or (position-if (lambda (c) (find c '(#\Space #\Newline #\Tab #\Return #\( #\) #\" #\' #\;))) s :start i) n))
                      (x (subseq s i e)) (digits (if (and (> (length x) 1) (find (char x 0) "+-")) 1 0)))
                 (setf i e)
                 (if (every #'digit-char-p (subseq x digits)) (parse-integer x) (rsym x)))))
      (loop do (space) while (< i n) collect (form)))))

(defmacro sym-is (x name) `(eq ,x (load-time-value (rsym ,name))))

;;; What a file declares.

(defstruct judgment name ascii ins outs flags rules fn sources)
(defstruct operation name ascii min max fn)
(defstruct rtable name ascii keys outs rest rows)

(defvar *names* (make-hash-table :test 'eq) "What each name the rules may call is.")
(defvar *literals* nil)
(defvar *words* nil "The vocabulary the file being compiled declares.")

(defvar *file-prefix* "" "Set for a rules file but the type rules, to name its functions.")
(defun fn-name (prefix ascii) (intern (format nil "~a~a/~a" *file-prefix* prefix (symbol-name ascii)) :cl-shanks.check))
(defun line-sym-p (x) (and (symbolp x) x (let ((n (symbol-name x))) (or (every (lambda (c) (char= c #\─)) n) (and (>= (length n) 3) (every (lambda (c) (char= c #\-)) n))))))
(defun after-arrow (l) (let ((m (member (rsym "→") l))) (values (ldiff l m) (cdr m))))

(defun sources (l)
  "The \"FILE:LINE\"s of ponyc's that the (source reverse-engineered ...) forms in L name."
  (loop for x in l when (and (consp x) (sym-is (car x) "source") (sym-is (second x) "reverse-engineered"))
        append (loop for s in (cddr x) when (prefix-p* "ponyc:" s) collect (subseq s 6))))
(defun prefix-p* (p s) (and (>= (length s) (length p)) (string= p s :end2 (length p))))

(defun parse-rule (r)
  "(NAME PREMISES CONCLUSION SOURCES) of a (rule ...) form, in either order."
  (let ((l (remove-if (lambda (x) (and (consp x) (sym-is (car x) "source"))) (cdr r))) (sources (sources (cdr r))))
    (if (or (consp (car l)) (line-sym-p (car l)))
        (let ((m (member-if #'line-sym-p l)))
          (unless (= (length m) 3) (error "a rule without one line: ~s" r))
          (list (second m) (ldiff l m) (third m) sources))
        (list (car l) (remove-if #'line-sym-p (butlast (cdr l))) (car (last l)) sources))))

(defparameter *undeclared* (list (rsym "member"))
  "Words the rules use that their file doesn't declare, to go when it is
corrected.  (member X L), version 3's, is the rest of L from X.")

(defun declare-form (f)
  (let ((flags nil) (x f))
    (loop while (member (car x) (mapcar #'rsym '("total" "pure" "effects" "coinductive"))) do (push (symbol-name (pop x)) flags))
    (flet ((claim (name thing)
             (when (gethash name *names*) (error "~a is declared twice" name))
             (setf (gethash name *names*) thing)))
      (cond
        ((sym-is (car x) "judgment")
         (let* ((ascii (when (symbolp (second x)) (second x))) (l (if ascii (cddr x) (cdr x))) (sig (car l)))
           (multiple-value-bind (ins outs) (after-arrow (cdr sig))
             (let ((ascii (or ascii (car sig))))
               (claim (car sig)
                      (make-judgment :name (car sig) :ascii ascii :ins ins :outs outs :flags flags :fn (fn-name "J" ascii) :sources (sources (cdr l))
                                     :rules (loop for r in (cdr l) when (and (consp r) (sym-is (car r) "rule")) collect (parse-rule r))))))))
        ((sym-is (car x) "operation")
         (let* ((ascii (second x)) (name (if (symbolp (third x)) (third x) ascii)) (a (cdr (assoc (rsym "arity") (remove-if-not #'consp x)))))
           (claim name (make-operation :name name :ascii ascii :min (first a) :max (second a) :fn (fn-name "OP" ascii)))))
        ((sym-is (car x) "table")
         (destructuring-bind (name doc cols . rows) (cdr x)
           (declare (ignore doc))
           (multiple-value-bind (keys outs) (after-arrow cols)
             (let* ((lastc (symbol-name (car (last cols)))) (rest (and (> (length lastc) 3) (string= "..." lastc :start2 (- (length lastc) 3)))))
               (claim name (make-rtable :name name :ascii name :keys keys :outs outs :rest rest :rows rows))))))
        ((sym-is (car x) "literals") (setf *literals* (cdr x)))
        ((sym-is (car x) "vocabulary") (setf *words* (append *undeclared* (remove-duplicates (mapcar #'caar (cdr x))))))))))

;;; Which pass of ponyc's gives a message: .errors says where in ponyc
;;; each is reported and by which pass, and a rule says where in ponyc
;;; it comes from.

(defparameter *errors-file* (read-rules (merge-pathnames "spec/pony-0.78.2/pony-0.78.2.errors" *top*)))
(defparameter *passes* (cdr (assoc (rsym "passes") *errors-file*)))
(defun pass-index (p) (or (position p *passes*) (error "no pass ~a" p)))
(defparameter *wrong-passes*
  ;; Corrections for .errors, which the conformance suite shows: the
  ;; first is given by the expr pass's code, with others of that pass's
  ;; (ponyc/00894), the second is not said where a use
  ;; before it is wrong too (ponyc/00990).  The third is ponyc's even when
  ;; it stops after its syntax pass, as .divergences says (ponyc/00803).
  '(("left side must be something that can be assigned to" "expr/operator.c:583" "expr")
    ("Local variable %s is not assigned a value in all code paths" "ast/symtab.c:320" "expr")
    ("invalid provides type. Can only be interfaces, traits and intersects of those." nil "syntax")))
(defparameter *messages*
  (loop for f in *errors-file* when (sym-is (car f) "error")
        collect (let ((source (second (assoc (rsym "source") (cddr f)))))
                  (list (second f)
                        (let ((w (find-if (lambda (w) (and (string= (first w) (second f)) (or (null (second w)) (string= (second w) source)))) *wrong-passes*)))
                          (if w (rsym (third w)) (second (assoc (rsym "pass") (cddr f)))))
                        source))))
(defun earliest (passes) (and passes (reduce (lambda (a b) (if (< (pass-index b) (pass-index a)) b a)) passes)))
(defun source-file (s) (subseq s 0 (position #\: s)))
(defun source-line (s) (parse-integer s :start (1+ (position #\: s))))
(defun message-pass (fmt sources)
  "The pass that gives the message FMT of a rule from SOURCES, if the
files say; else nil, to be told by the message (see TEXT-PASS)."
  (when (and (stringp fmt) (> (length (remove-if-not #'alpha-char-p fmt)) 6))
    (let ((all (remove fmt *messages* :key #'car :test-not #'string=)))
      (earliest (mapcar #'second (or (remove-if-not (lambda (m) (member (third m) sources :test #'string=)) all) all))))))

;;; Expressions.  *VARS* maps the metavariables bound so far to Lisp's.

(defvar *vars* nil)
(defvar *decls* nil "Lisp variables the form being compiled needs.")
(defvar *in* nil "The judgment and rule being compiled, for errors.")
(defun oops (fmt &rest args) (error "rules, ~a/~a: ~?" (judgment-ascii (first *in*)) (second *in*) fmt args))

(defun new-var (x) (let ((v (make-symbol (symbol-name x)))) (push (cons x v) *vars*) v))
(defmacro with-decls ((form decls) make &body body)
  "FORM and the variables it needs, DECLS, are what MAKE makes."
  `(multiple-value-bind (,form ,decls) (let ((*decls* nil)) (let ((f ,make)) (values f *decls*))) ,@body))
(defun wrap-decls (make)
  (with-decls (f ds) (funcall make) (if ds `(let ,(mapcar #'list ds) ,f) f)))

(defun constant-p* (x) (or (null x) (eq x t) (numberp x) (stringp x) (and (consp x) (eq (car x) 'quote))))
(defun constant-value* (x) (if (consp x) (second x) x))
(defun eq-able (x) (and (constant-p* x) (let ((v (constant-value* x))) (or (symbolp v) (typep v 'fixnum)))))
(defun equal-form (a b) (if (or (eq-able a) (eq-able b)) `(eql ,a ,b) `(equal ,a ,b)))
(defun member-form (x l)
  (if (and (constant-p* l) (every (lambda (v) (or (symbolp v) (typep v 'fixnum))) (constant-value* l)))
      `(and (member ,x ,l) t) `(and (member ,x ,l :test #'equal) t)))

(defun datum (l)
  (cond ((null l) nil)
        ((atom (cdr (last l))) (if (cdr (last l))
                                   `(list* ,@(mapcar #'cx-e (append (butlast l) (list (car (last l))))) ,(cx-e (cdr (last l))))
                                   `(list ,@(mapcar #'cx-e l))))))

(defun proper-p (l) (null (cdr (last l))))

(defun cx-e (x)
  (cond
    ((or (null x) (eq x t) (numberp x) (stringp x)) x)
    ((symbolp x)
     (let ((v (assoc x *vars*)))
       (cond (v (cdr v))
             ((member x *literals*) `',x)
             (t (oops "~a isn't bound" x)))))
    ((not (symbolp (car x))) (datum x))
    ((sym-is (car x) "quote") (let ((d (second x))) (if (or (null d) (eq d t) (numberp d) (stringp d)) d `',d)))
    ((not (proper-p x)) (datum x))
    (t (let ((w (get (car x) 'word)) (g (gethash (car x) *names*)))
         (cond ((and w (member (car x) *words*)) (apply w (cdr x)))
               (g (cx-call g (cdr x)))
               (t (datum x)))))))

(defun cx-call (g args)
  (etypecase g
    (judgment
     (unless (= (length args) (length (judgment-ins g))) (oops "~a takes ~d" (judgment-name g) (length (judgment-ins g))))
     (let ((call `(,(judgment-fn g) ,@(mapcar #'cx-e args))) (n (length (judgment-outs g))))
       (case n
         (0 `(values ,call)) (1 `(nth-value 1 ,call))
         (t (let ((vs (loop repeat n collect (gensym "O")))) `(multiple-value-bind (ok ,@vs) ,call (and ok (list ,@vs))))))))
    (operation
     (unless (<= (operation-min g) (length args) (operation-max g)) (oops "~a: ~d arguments" (operation-name g) (length args)))
     (cx-operation (symbol-name (operation-ascii g)) (operation-fn g) args))
    (rtable
     (let* ((k (length (rtable-keys g))) (n (length (rtable-outs g)))
            (row `(find-row ',(rtable-rows g) ,@(mapcar #'cx-e args))))
       (unless (= k (length args)) (oops "~a has ~d keys" (rtable-name g) k))
       (cond ((= n 0) `(and ,row t))
             ((and (= n 1) (rtable-rest g)) `(nthcdr ,k ,row))
             ((= n 1) `(nth ,k ,row))
             (t `(nthcdr ,k ,row)))))))

(defun name-arg (x) (unless (and (symbolp x) x) (oops "~s should be a name" x)) `',x)
(defun cx-operation (ascii fn args)
  (cond
    ((string= ascii "gamma")
     (if (cdr args)
         (if (string= (symbol-name (first args)) "env")
             `(find-local ,(cx-e (second args)))
             `(assoc ,(cx-e (second args)) (gamma ,(name-arg* (first args))) :test #'equal))
         `(gamma ,(name-arg* (first args)))))
    ((string= ascii "set-gamma") `(setf (gamma ,(name-arg* (first args))) ,(cx-e (second args))))
    ((string= ascii "table-rows") `',(rtable-rows (gethash (first args) *names*)))
    ((member ascii '("context") :test #'string=) `(,fn ,(name-arg (first args))))
    ((string= ascii "note") `(,fn ,(name-arg (first args)) ,@(mapcar #'cx-e (cdr args))))
    ((member ascii '("entity-part" "method-part" "local-part" "node-part") :test #'string=)
     `(,fn ,(cx-e (first args)) ,(name-arg (second args))))
    (t `(,fn ,@(mapcar #'cx-e args)))))
(defun name-arg* (x) (name-arg x) x)

;;; Binder forms: X, or a pattern that takes the element apart.

(defun binder (x make)
  "A function of one argument, bound as the binder pattern X says."
  (let ((*vars* *vars*) (e (gensym "E")) (lets nil))
    (labels ((take (p form)
               (cond ((sym-is p "_")) ((null p))
                     ((symbolp p) (let ((v (new-var p))) (push `(,v ,form) lets)))
                     (t (take (car p) `(car ,form)) (take (cdr p) `(cdr ,form))))))
      (take x e)
      (let ((body (wrap-decls make)))
        `(lambda (,e) (declare (ignorable ,e))
           (let* ,(reverse lets) (declare (ignorable ,@(mapcar #'car lets))) ,body))))))

(defmacro defword (name args &body body)
  `(setf (get (rsym ,name) 'word) (lambda ,args ,@body)))
(defmacro defwords (&rest pairs)
  "Words that are Lisp functions: (NAME LISP)."
  `(progn ,@(loop for (n f) in pairs
                  collect `(setf (get (rsym ,n) 'word) (lambda (&rest a) (cons ',f (mapcar #'cx-e a)))
                                 (get (rsym ,n) 'word-fn) ',f))))
(defwords ("not" not) ("first" car) ("rest" cdr) ("second" cadr) ("nth" nth) ("head" head) ("length" length)
  ("null?" null) ("list" list) ("cons" cons) ("append" append) ("reverse" reverse) ("zip" zip)
  ("concatenate" concat) ("delete-duplicates" dedupe) ("eq?" eq) ("memq" member)
  ("<" <) ("<=" <=) (">" >) ("dec" 1-) ("inc" 1+) ("symbol->string" symbol-text) ("string->symbol" rsym)
  ("string-prefix?" prefix-p) ("string-downcase" string-downcase) ("string-split" split-string) ("string-join" join-strings)
  ("string->number" digits-number) ("float?" floatp) ("symbol?" symbolp) ("pair?" consp) ("fail" rules-fail))
;; The numbers file's.
(defwords ("+" +) ("-" -) ("*" *) ("quotient" quotient) ("remainder" rem) ("modulo" mod) ("expt" expt)
  ("bit-and" logand) ("bit-or" logior) ("bit-xor" logxor) ("integer?" integerp) ("nan?" nan-p*)
  ("infinite?" infinite-p*) ("truncate" quotient))
(defword "quote" (d) `',d)
(defword "and" (&rest a) `(and ,@(mapcar #'cx-e a)))
(defword "or" (&rest a) `(or ,@(mapcar #'cx-e a)))
(defword "begin" (&rest a) `(progn ,@(mapcar #'cx-e a)))
(defword "if" (c a &optional b) `(if ,(cx-e c) ,(cx-e a) ,(cx-e b)))
(defword "cond" (&rest cs) `(cond ,@(loop for (c e) in cs collect `(,(if (sym-is c "else") t (cx-e c)) ,(cx-e e)))))
(defword "case" (x &rest cs)
  (let ((v (gensym "K")))
    `(let ((,v ,(cx-e x)))
       (cond ,@(loop for (ks e) in cs collect (list (if (sym-is ks "else") t (member-form v `',ks)) (cx-e e)))))))
(defword "=" (a b) (equal-form (cx-e a) (cx-e b)))
(defword "≠" (a b) `(not ,(equal-form (cx-e a) (cx-e b))))
(defun in-form (x l)
  (if (and (consp l) (sym-is (car l) "dom"))
      `(and (assoc ,(cx-e x) (gamma ,(rsym "tparams"))) t)
      (member-form (cx-e x) (cx-e l))))
(defword "∈" (x l) (in-form x l))
(defword "∉" (x l) `(not ,(in-form x l)))
(defword "member" (x l) `(member ,(cx-e x) ,(cx-e l) :test #'equal))
(defword "dom" (d) (declare (ignore d)) `(mapcar #'car (gamma ,(rsym "tparams"))))
(defword "Δ" (n) `(cdr (assoc ,(cx-e n) (gamma ,(rsym "tparams")))))
(defword "builtin" (n) `(builtin-type ,(name-arg n)))
(defword "function" (f) `#',(or (get f 'word-fn) (oops "~a isn't a function of the vocabulary" f)))
(defword "fn" (xs e)
  (let ((*vars* *vars*)) (let ((vs (mapcar #'new-var xs))) `(lambda ,vs (declare (ignorable ,@vs)) ,(cx-e e)))))
(macrolet ((binders (&rest l)
             `(progn ,@(loop for (n f) in l
                             collect `(defword ,n (a b &optional (l nil v4) (p nil))
                                        (if v4 (progn (unless (sym-is b "∈") (oops "~a needs ∈" ,n))
                                                      (list ',f (binder a (lambda () (cx-e p))) (cx-e l)))
                                            (list ',f (cx-e a) (cx-e b))))))))
  (binders ("find" find-if) ("filter" remove-if-not) ("remove" remove-if) ("map" mapcar) ("any" some) ("every" every)))

;;; Patterns: a form true if VALUE, a variable, matches.

(defun cx-p (p v)
  (cond
    ((null p) `(null ,v))
    ((sym-is p "_") t)
    ((or (eq p t) (member p *literals*)) `(eq ,v ',p))
    ((numberp p) `(eql ,v ,p))
    ((stringp p) `(equal ,v ,p))
    ((symbolp p) (let ((old (assoc p *vars*)))
                   (if old `(equal ,(cdr old) ,v)
                       (let ((n (new-var p))) (push n *decls*) `(progn (setq ,n ,v) t)))))
    ((and (sym-is (car p) "@") (= (length p) 3) (proper-p p)) `(and ,(cx-p (second p) v) ,(cx-p (third p) v)))
    ((and (sym-is (car p) "or") (proper-p p)) `(or ,@(mapcar (lambda (q) (cx-p q v)) (cdr p))))
    ((sym-is (car p) "quote") `(equal ,v ,p))
    (t (let ((h (gensym "H")) (r (gensym "R")))
         `(and (consp ,v)
               (let ((,h (car ,v)) (,r (cdr ,v))) (declare (ignorable ,h ,r))
                 (and ,(cx-p (car p) h) ,(cx-p (cdr p) r))))))))

;;; Premises: a form true if it holds, setting what it binds.

(defun cx-premises (ps) `(and ,@(mapcar #'cx-premise ps) t))
(defun over (p quantifier)
  (destructuring-bind (x in l . ps) p
    (unless (sym-is in "∈") (oops "~s needs ∈" p))
    (list quantifier (binder x (lambda () (cx-premises ps))) (cx-e l))))

(defun cx-premise (p)
  (let ((h (car p)) (a (cdr p)))
    (cond
      ((sym-is h "when") `(and ,@(mapcar #'cx-e a)))
      ((sym-is h "if") (cx-e (car a)))
      ((sym-is h "unless") `(not ,(cx-e (car a))))
      ((sym-is h "≡") (let ((v (gensym "V")) (e (cx-e (second a)))) `(let ((,v ,e)) (declare (ignorable ,v)) ,(cx-p (first a) v))))
      ((sym-is h "¬") (let ((*vars* *vars*)) `(not ,(wrap-decls (lambda () (cx-premises a))))))
      ((sym-is h "∀") (over a 'every))
      ((sym-is h "∃")
       ;; What it binds stays bound, for the first element that will do.
       (destructuring-bind (x in l . ps) a
         (declare (ignore in))
         (let* ((e (gensym "E")) (list (cx-e l))
                (pat (labels ((take (q form)
                                (cond ((or (null q) (sym-is q "_")) nil)
                                      ((symbolp q) (let ((v (new-var q))) (push v *decls*) `((setq ,v ,form))))
                                      (t (append (take (car q) `(car ,form)) (take (cdr q) `(cdr ,form)))))))
                       (take x e))))
           `(dolist (,e ,list nil) ,@pat (when ,(cx-premises ps) (return t))))))
      ((sym-is h "do") `(progn ,@(mapcar #'cx-e a) t))
      ((sym-is h "with")
       (let ((vs (loop for (k e) in (car a) collect (list k (gensym "W") (cx-e e)))))
         `(let ,(mapcar #'cdr vs) (let-gamma ,(loop for (k v) in vs collect (list (name-arg* k) v)) ,(cx-premises (cdr a))))))
      ((sym-is h "expect")
       `(or ,(cx-premise (first a))
            (progn (rules-report ',(judgment-ascii (first *in*)) ',(second *in*) ,(second a) (list ,@(mapcar #'cx-e (cddr a)))
                          ',(message-pass (second a) (third *in*))) t)))
      (t (let ((g (gethash h *names*)))
           (unless (judgment-p g) (oops "~s isn't a premise" p))
           (let* ((k (length (judgment-ins g))) (outs (nthcdr k a)) (vs (loop repeat (length outs) collect (gensym "O"))))
             (unless (= (length a) (+ k (length (judgment-outs g)))) (oops "~a: ~d positions" h (length a)))
             (let ((call `(,(judgment-fn g) ,@(mapcar #'cx-e (subseq a 0 k)))))
               (if outs
                   `(multiple-value-bind (ok ,@vs) ,call (declare (ignorable ,@vs))
                      (and ok ,@(mapcar #'cx-p outs vs)))
                   call))))))))

(defun cx-rule (j rule args)
  (destructuring-bind (name premises conclusion &optional sources) rule
    (let ((*in* (list j name (or sources (judgment-sources j)))) (*vars* nil))
      (unless (eq (car conclusion) (judgment-name j)) (oops "concludes ~s" (car conclusion)))
      (unless (= (length (cdr conclusion)) (+ (length args) (length (judgment-outs j)))) (oops "the conclusion has ~d positions" (length (cdr conclusion))))
      (wrap-decls
       (lambda ()
         (let* ((k (length args))
                (match (loop for p in (cdr conclusion) for v in args
                             ;; A name for a whole input is the input.
                             collect (if (and p (symbolp p) (not (eq p t)) (not (sym-is p "_")) (not (member p *literals*)) (not (assoc p *vars*)))
                                         (progn (push (cons p v) *vars*) t)
                                         (cx-p p v))))
                (ps (mapcar #'cx-premise premises)))
           `(when (and ,@match ,@ps)
              (return-from judgment (values t ,@(mapcar #'cx-e (nthcdr (1+ k) conclusion)))))))))))

(defvar *cached* nil "ASCII names of the pure judgments whose answers are kept.")

(defparameter *wrapped* '("subtype" "safe-to-move" "method-sub" "expr")
  "Judgments host.lisp puts something around: its J/NAME calls JR/NAME, the
rules.  What each adds isn't in the rules file, but should be.")

(defun cx-judgment (j)
  (let* ((args (loop for x in (judgment-ins j) collect (make-symbol (symbol-name x))))
         (fn (if (member (symbol-name (judgment-ascii j)) *wrapped* :test #'string=) (fn-name "JR" (judgment-ascii j)) (judgment-fn j)))
         (body `(block judgment
                  ,@(mapcar (lambda (r) (cx-rule j r args)) (judgment-rules j))
                  ,(if (member "total" (judgment-flags j) :test #'string=)
                       `(rules-fail "no rule of ~a applies to ~s" ,(symbol-name (judgment-ascii j)) (list ,@args))
                       nil))))
    (cond ((member "coinductive" (judgment-flags j) :test #'string=)
           (let ((assumed (intern (format nil "*~a-ASSUMED*" fn) :cl-shanks.check)))
             `((defvar ,assumed nil)
               (defun ,fn ,args
                 (let ((goal (list ,@args)))
                   (or (and (member goal ,assumed :test #'equal) t)
                       (let ((,assumed (cons goal ,assumed))) ,body)))))))
          (t `((defun ,fn ,args (declare (ignorable ,@args)) ,body))))))

(defun compile-rules (file)
  "The Lisp for the judgments of FILE."
  (let ((*literals* nil) (*words* nil) (js nil))
    (clrhash *names*)
    (dolist (f (read-rules file)) (declare-form f))
    (maphash (lambda (k g) (declare (ignore k)) (when (judgment-p g) (push g js))) *names*)
    (dolist (w *words*) (unless (get w 'word) (error "~a: the vocabulary has ~a, which this doesn't implement" file w)))
    `((declaim (ftype function ,@(mapcar #'judgment-fn js)))
      ,@(loop for j in (reverse js) when (judgment-rules j) append (cx-judgment j)))))
) ; eval-when

;;; The vocabulary at run time

(declaim (inline head))
(defun head (x) (if (consp x) (car x) nil))
(defun zip (a b) (mapcar #'cons a b))
(defun concat (ls) (apply #'append ls))
(defun dedupe (l) (if (cdr l) (remove-duplicates l :test #'equal :from-end t) l))
(defun quotient (a &optional (b 1)) (values (truncate a b)))
(defun nan-p* (x) (and (floatp x) (/= x x)))
(defun infinite-p* (x) (and (floatp x) (= x x) (> (abs x) most-positive-double-float)))
(defun symbol-text (s) (if (symbolp s) (case s ((nil) "nil") ((t) "t") (t (symbol-name s))) (error "~s isn't a symbol" s)))
(defun prefix-p (p s) (let ((n (length p))) (and (>= (length s) n) (string= p s :end2 n))))
(defun split-string (s sep)
  (loop with i = 0 for j = (search sep s :start2 i) collect (subseq s i j) while j do (setf i (+ j (length sep)))))
(defun join-strings (l sep) (with-output-to-string (o) (loop for (x . more) on l do (write-string x o) (when more (write-string sep o)))))
(defun digits-number (s) (and (plusp (length s)) (every (lambda (c) (char<= #\0 c #\9)) s) (parse-integer s)))
(defun rules-fail (fmt &rest args) (error "the rules: ~?" fmt args))
(defun find-row (rows &rest keys)
  (find-if (lambda (r) (every #'equal keys r)) rows))
(define-compiler-macro find-row (rows &rest keys)
  (if (and (= (length keys) 1)) `(assoc ,(car keys) ,rows :test #'equal) `(find-row-1 ,rows (list ,@keys))))
(defun find-row-1 (rows keys) (find-if (lambda (r) (every #'equal keys r)) rows))

;;; The goals: answers of the judgments that ask nothing of a checker.

(defun run-goals (file)
  "(COUNT . DIFFERENCES) for the goals of FILE."
  (let ((bad nil) (n 0))
    (dolist (g (read-rules file) (cons n (nreverse bad)))
      (destructuring-bind (name inputs want) g
        (let* ((j (gethash name *names*)) (r (multiple-value-list (apply (judgment-fn j) inputs)))
               (got (if (judgment-outs j) (and (car r) (cdr r)) (and (car r) t))))
          (incf n)
          (unless (equal got want) (push (list name inputs want got) bad)))))))

(defmacro include-rules (file) `(progn ,@(compile-rules (merge-pathnames file *top*))))
