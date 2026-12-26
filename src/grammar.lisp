;;;; grammar.lisp --- ponyc's parser, compiled from the shared grammar.
;;;;
;;;; Shanks interprets pony-0.78.2.grammar's productions as ponyc's
;;;; parserapi.c does.  Here each production becomes a Lisp function
;;;; when cl-shanks is built, with the same items, builders, deferred
;;;; nodes, defaults and restarts, so the tree is ponyc's own.

(in-package :cl-shanks)

(defstruct (pn (:constructor make-pn (id value line &optional kids)))
  "A node of ponyc's tree."
  (id nil :type symbol) value (line 0) (kids nil :type list) (flags nil) (ann nil)
  ;; For the checker's order of errors: its token, and the first and last
  ;; tokens of the rule that made it, or took its parentheses in.
  (tok nil) (span nil) (outer nil))

(defmethod print-object ((n pn) s)
  (format s "(~a~@[ ~s~]~{ ~s~})" (pn-id n) (pn-value n) (pn-kids n)))

(declaim (inline kid))
(defun kid (n i) (nth i (pn-kids n)))

;; The parser's state, as parserapi.c's parser_t.
(defvar *t* nil) (declaim (type (or null toks) *t*))
(declaim (type fixnum *pos*))
(defvar *last-toks* nil "The tokens of the file parsed last.")
(defglob *pos* 0)
(defglob *last-matched* nil)
(defglob *next-flags* nil)
(defglob *failed* nil)
(defglob *errors* nil)
(defglob *found* nil)
(defglob *kindv* #())
(declaim (type simple-vector *kindv*))

(defstruct (st (:constructor make-st ()))
  "One production being parsed (rule_state_t)."
  (ast nil) (tail nil) (last nil) (restart nil) (deflt 'tk_lex_error) (matched nil)
  (deferred nil) (deferred-line 0))

(defun token-desc (tk)
  (case tk
    (tk_eof "EOF") (tk_id "id") (tk_string "string literal") (tk_int "int literal")
    (tk_float "float literal") (tk_true "true literal") (tk_false "false literal")
    (t (or (second (or (assoc tk (grammar-section 'symbols)) (assoc tk (grammar-section 'keywords))
                       (assoc tk (grammar-section 'abstract))))
           "UNKNOWN"))))

(defun token-text (i)
  (let ((tk (svref *kinds* (svref *kindv* i))) (v (svref (toks-values *t*) i)))
    (case tk
      (tk_id (symbol-name v))
      (tk_string (octets-string v))
      ((tk_int tk_float) (princ-to-string v))
      (t (token-desc tk)))))

(declaim (inline cur))
(defun cur () (the fixnum (svref *kindv* *pos*)))
(defun line-of (i)
  (svref (toks-lines *t*) (if (and (= (the fixnum (svref *kindv* i)) (k tk_eof)) (> i 0)) (1- i) i)))

(defun perr (line fmt &rest args) (push (list line (apply #'format nil fmt args)) *errors*))

(defun add-default (st new)
  (declare (type st st) (type pn new))
  (if (eq (pn-id new) 'tk_flatten)
      (dolist (kid (pn-kids new)) (add-default st kid))
      (let ((c (list new)) (ast (st-ast st)))
        (if (st-tail st)
            (setf (cdr (st-tail st)) c)
            (setf (pn-kids ast) (nconc (pn-kids ast) c)))
        (setf (st-tail st) c (st-last st) new))))

(defun process-deferred (st)
  (declare (type st st))
  (when (st-deferred st)
    (setf (st-ast st) (make-pn (st-deferred st) nil (st-deferred-line st))
          (st-tail st) nil
          (st-deferred st) nil)))

(defun add-ast (st new build)
  (declare (type st st))
  (process-deferred st)
  (if (null (st-ast st))
      (setf (st-ast st) new (st-tail st) nil (st-last st) nil)
      (ecase build
        (default (add-default st new))
        (infix (push (st-ast st) (pn-kids new))
         (setf (st-ast st) new (st-tail st) nil (st-last st) nil))
        (infix-reverse (setf (pn-kids new) (append (pn-kids new) (list (st-ast st)))
                             (st-ast st) new (st-tail st) nil))
        (annotation (setf (pn-ann (st-ast st)) new)))))

(defun add-deferrable (st id &optional (line (line-of *pos*)))
  (declare (type st st))
  (if (and (not (st-matched st)) (null (st-ast st)) (not (st-deferred st)))
      (setf (st-deferred st) id (st-deferred-line st) line)
      (add-ast st (make-pn id nil line) 'default)))

(defun ditch-restart (st)
  (loop until (member (svref *kinds* (cur)) (st-restart st)) do (incf *pos*)))

(defun handle-found (st new build)
  (declare (type st st))
  (setf *found* t (st-matched st) t)
  (when new (add-ast st new build))
  (setf (st-deflt st) 'tk_lex_error)
  :ok)

(defun handle-not-found (st desc terminating)
  (declare (type st st))
  (setf *found* nil)
  (let ((d (st-deflt st)))
    (cond ((not (eq d 'tk_lex_error))
           (unless (eq d 'tk_eof) (add-deferrable st d (line-of (max 0 (1- *pos*)))))
           (setf (st-deflt st) 'tk_lex_error)
           :ok)
          ((not (st-matched st)) (setf (st-ast st) nil) :notfound)
          (t
           (cond ((null *last-matched*) (perr (line-of *pos*) "no code found"))
                 (terminating (perr (if (st-ast st) (pn-line (st-ast st)) (line-of *pos*))
                                    "unterminated ~a" terminating))
                 (t (perr (line-of *pos*) "expected ~a after ~a" desc
                          (if (integerp *last-matched*) (token-text *last-matched*) *last-matched*))))
           (setf *failed* t (st-ast st) nil)
           (if (st-restart st) (progn (ditch-restart st) nil) :error)))))

(defun propagate-error (st)
  (setf (st-ast st) nil *failed* t)
  (if (st-restart st) (progn (ditch-restart st) nil) :error))

(defun take (make)
  (let ((i *pos*))
    (setf *pos* (1+ i))
    (when make
      (let ((n (make-pn (svref *kinds* (svref *kindv* i)) (svref (toks-values *t*) i) (line-of i))))
        (setf (pn-tok n) i)
        (when *next-flags* (setf (pn-flags n) *next-flags* *next-flags* nil))
        n))))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defparameter *productions*
    (loop for f in *grammar* when (eq (car f) 'production) collect (cons (second f) (cdddr f))))

  (defun first-of (items firsts)
    "(KINDS . NULLABLE) of ITEMS, given FIRSTS for the productions so far."
    (let ((ids nil) (nullable t))
      (loop while (and items nullable)
            do (destructuring-bind (op . args) (pop items)
                 (flet ((names (names) (dolist (n names) (setf ids (append (car (gethash n firsts)) ids)))))
                   (case op
                     ((token skip terminate) (setf ids (append (cdr args) ids) nullable nil))
                     (rule (names (cdr args))
                      (setf nullable (some (lambda (n) (cdr (gethash n firsts))) (cdr args))))
                     (seq (names (cdr args)))
                     (seq-stop-after (names (second args)))
                     (annotate (names args))
                     ((if while) (unless (eq (car args) 'tk_newline) (push (car args) ids)))
                     (if-else
                      (let ((a (first-of (second args) firsts)) (b (first-of (third args) firsts)))
                        (unless (eq (car args) 'tk_newline) (push (car args) ids))
                        (setf ids (append (car a) (car b) ids) nullable (or (cdr a) (cdr b)))))
                     ((opt opt-none) (setf ids (append (car (first-of (list (car args)) firsts)) ids)))
                     (opt-default (setf ids (append (car (first-of (list (cadr args)) firsts)) ids)))))))
      (cons (remove-duplicates ids) nullable)))

  (defparameter *firsts*
    (let ((h (make-hash-table)) (changed t))
      (dolist (p *productions*) (setf (gethash (car p) h) (cons nil nil)))
      (loop while changed
            do (setf changed nil)
               (dolist (p *productions*)
                 (let ((f (first-of (cdr p) h)) (old (gethash (car p) h)))
                   (unless (and (= (length (car f)) (length (car old))) (eq (cdr f) (cdr old)))
                     (setf (gethash (car p) h) f changed t)))))
      h))

  (defun kind-set (ids)
    (let ((b (make-array 256 :element-type 'bit :initial-element 0)))
      (dolist (i ids b) (setf (sbit b (kind-index i)) 1))))

  (defun rule-fn (name) (intern (format nil "PARSE/~a" name) :cl-shanks))

  (defun gen-token-set (desc terminating ids make)
    (if (member 'tk_newline ids)
        `(progn (setf *found* (svref (toks-newlines *t*) *pos*) (st-deflt st) 'tk_lex_error) :ok)
        `(if (let ((c (cur))) (or ,@(loop for i in ids collect `(= c ,(kind-index i)))))
             (progn (setf *last-matched* *pos*)
                    (handle-found st (take ,make) 'default))
             (handle-not-found st ,(or desc `(token-desc ',(car ids))) ,terminating))))

  (defun gen-rule-set (desc names annotate)
    `(let ((build ',(if annotate 'annotation 'default)))
       (declare (ignorable build))
       (block rules
         ,@(loop for n in names
                 for f = (gethash n *firsts*)
                 ;; The builder a rule sets before its first token
                 ;; stays set even when the rule isn't found.
                 for b = (let ((i (find 'build (cdr (assoc n *productions*)) :key #'car))) (second i))
                 for call = `(let ((r (,(rule-fn n) ,desc)))
                               (cond ((eq r :error) (return-from rules (propagate-error st)))
                                     ((not (eq r :notfound))
                                      (setf *last-matched* ,desc)
                                      (return-from rules (handle-found st r build)))))
                 when b collect `(setf build ',b)
                 collect (if (cdr f) call
                             `(when (= 1 (sbit ,(kind-set (car f)) (cur))) ,call)))
         (handle-not-found st ,desc nil))))

  (defun gen-items (items)
    "A form that runs ITEMS in turn: :ok, or what the rule returns."
    (cond ((null items) :ok)
          ((null (cdr items)) (gen-item (car items)))
          (t `(let ((r ,(gen-item (car items))))
                (if (eq r :ok) ,(gen-items (cdr items)) r)))))

  (defun gen-item (item)
    (destructuring-bind (op . a) item
      (ecase op
        (node `(progn (add-deferrable st ',(first a)) :ok))
        (token (gen-token-set (first a) nil (rest a) t))
        (skip (gen-token-set (first a) nil (rest a) nil))
        (terminate (gen-token-set nil (first a) (rest a) nil))
        (rule (gen-rule-set (first a) (rest a) nil))
        (seq `(loop (setf (st-deflt st) 'tk_eof)
                    (let ((r ,(gen-rule-set (first a) (rest a) nil)))
                      (unless (and (eq r :ok) *found*) (return r)))))
        (seq-stop-after
         `(loop (when (and (st-last st) (member (pn-id (st-last st)) ',(third a))) (return :ok))
                (setf (st-deflt st) 'tk_eof)
                (let ((r ,(gen-rule-set (first a) (second a) nil)))
                  (unless (and (eq r :ok) *found*) (return r)))))
        (if `(progn (setf (st-deflt st) 'tk_none)
                    (let ((r ,(gen-token-set nil nil (list (first a)) nil)))
                      (cond ((not (eq r :ok)) r) (*found* ,(gen-items (rest a))) (t :ok)))))
        (if-else `(progn (setf (st-deflt st) 'tk_eof)
                         (let ((r ,(gen-token-set nil nil (list (first a)) nil)))
                           (cond ((not (eq r :ok)) r)
                                 (*found* ,(gen-items (second a)))
                                 (t ,(gen-items (third a)))))))
        (while `(loop (setf (st-deflt st) 'tk_eof)
                      (let ((r ,(gen-token-set nil nil (list (first a)) nil)))
                        (unless (and (eq r :ok) *found*) (return r))
                        (let ((r ,(gen-items (rest a))))
                          (unless (eq r :ok) (return r))))))
        (opt `(progn (setf (st-deflt st) 'tk_none) ,(gen-item (first a))))
        (opt-default `(progn (setf (st-deflt st) ',(first a)) ,(gen-item (second a))))
        (opt-none `(progn (setf (st-deflt st) 'tk_eof) ,(gen-item (first a))))
        (annotate `(progn (setf (st-deflt st) 'tk_eof) ,(gen-rule-set "annotations" a t)))
        (map-id `(progn (let ((x (st-ast st)))
                          (when (and x (eq (pn-id x) ',(first a))) (setf (pn-id x) ',(second a))))
                        :ok))
        (reorder `(let* ((x (st-ast st)) (kids (pn-kids x)))
                    (setf (pn-kids x) (list ,@(loop for i in a collect `(nth ,i kids)))
                          (st-tail st) nil (st-last st) nil)
                    :ok))
        (build :ok)
        (scope :ok)
        (set-flag `(progn (when (st-ast st) (pushnew ',(first a) (pn-flags (st-ast st)))) :ok))
        (set-child-flag :ok)
        (next-flags `(progn (setf *next-flags* ',a) :ok))
        (restart `(progn (setf (st-restart st) ',(append a '(tk_eof))) :ok))))))

(defun rule-complete (st desc start)
  (declare (type st st) (type fixnum start))
  (process-deferred st)
  (let ((ast (st-ast st)))
    (when (and ast (> *pos* start))
      (cond ((null (pn-span ast)) (setf (pn-span ast) (cons start (1- *pos*))))
            ((member 'ast_flag_in_parens (pn-flags ast)) (setf (pn-outer ast) (cons start (1- *pos*)))))))
  (cond ((or (null (st-restart st)) (member (svref *kinds* (cur)) (st-restart st))) (st-ast st))
        (t (perr (line-of *pos*) "unexpected token ~a after ~a" (token-text *pos*) desc)
           (setf *failed* t)
           (ditch-restart st)
           nil)))

(macrolet ((def ()
             `(progn
                (declaim (ftype function ,@(loop for p in *productions* collect (rule-fn (car p)))))
                ,@(loop for (name . items) in *productions*
                        collect `(defun ,(rule-fn name) (desc)
                                   (declare (ignorable desc)
                                            (optimize (speed 1) (safety 0) (debug 0)))
                                   (let* ((st (make-st)) (start *pos*) (r ,(gen-items items)))
                                     (declare (dynamic-extent st))
                                     (if (eq r :ok) (rule-complete st desc start) r)))))))
  (def))

(defun parse-octets (src file)
  "The tree of the Pony source SRC (bytes)."
  (handler-case
      (let* ((*t* (setf *last-toks* (lex src))))
        (setf *kindv* (toks-kinds *t*) *pos* 0 *last-matched* nil *next-flags* nil
              *failed* nil *errors* nil *found* nil)
        (let ((ast (parse/file "class, actor, primitive or trait")))
          (setf *kindv* #())
          (when (or *failed* *errors* (not (pn-p ast)))
            (let ((e (or (car (last *errors*)) (list 1 "no code found"))))
              (error 'pony-syntax-error :file file :line (first e) :text (second e) :all (reverse *errors*))))
          ast))
    (pony-syntax-error (e) (unless (err-file e) (setf (err-file e) file)) (error e))))
