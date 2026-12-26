;;;; lexer.lisp --- Pony source to tokens, as ponyc's lexer.c makes them.
;;;;
;;;; The keyword and symbol tables come from the shared grammar file
;;;; (spec/pony-0.78.2/pony-0.78.2.grammar), as in Shanks.  A file is
;;;; read as bytes.  Tokens are four parallel vectors: kind (a small
;;;; integer, see *KINDS*), value, line, and whether a newline came
;;;; before.

(in-package :cl-shanks)

(defmacro defglob (name value &optional doc)
  "A global variable, never bound: quicker than a special one."
  (declare (ignore doc))
  `(progn (declaim (sb-ext:global ,name)) (setq ,name ,value) ',name))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defparameter *grammar*
    (let ((*package* (find-package :cl-shanks))
          (file (merge-pathnames "spec/pony-0.78.2/pony-0.78.2.grammar" *top*)))
      (with-open-file (s file :external-format :utf-8)
        (loop for f = (read s nil s) until (eq f s) collect f)))
    "The forms of ponyc 0.78.2's grammar.")

  (defun grammar-section (name) (cdr (assoc name *grammar*)))

  ;; Every token kind the grammar names, numbered, so that first sets
  ;; are bit vectors.
  (defparameter *kinds*
    (let ((seen '(tk_eof tk_id tk_int tk_float tk_string tk_newline tk_lex_error)))
      (labels ((walk (x)
                 (cond ((and (symbolp x) x (> (length (symbol-name x)) 3)
                             (string= "TK_" (symbol-name x) :end2 3))
                        (pushnew x seen))
                       ((consp x) (walk (car x)) (walk (cdr x))))))
        (walk *grammar*))
      (coerce (reverse seen) 'simple-vector)))
  (defun kind-index (tk) (or (position tk *kinds*) (error "no token kind ~s" tk))))

(defmacro k (tk) (kind-index tk))

(define-condition pony-syntax-error (error)
  ((file :initarg :file :initform nil :accessor err-file)
   (line :initarg :line :reader err-line)
   (text :initarg :text :reader err-text)
   (all :initarg :all :initform nil :reader err-all))
  (:report (lambda (c s)
             (format s "~@[~a:~]~d: ~a" (err-file c) (err-line c) (err-text c)))))

(deftype octets () '(simple-array (unsigned-byte 8) (*)))
(deftype index () '(integer 0 #.(ash most-positive-fixnum -2)))

(defun read-octets (path)
  (with-open-file (s path :element-type '(unsigned-byte 8))
    (let ((v (make-array (file-length s) :element-type '(unsigned-byte 8))))
      (read-sequence v s)
      v)))

(defun bytes (string)
  (coerce (sb-ext:string-to-octets string :external-format :utf-8) 'octets))

(defun octets-string (v &optional (start 0) (end (length v)))
  (sb-ext:octets-to-string v :external-format '(:utf-8 :replacement #\?) :start start :end end))

(defparameter *keyword-table*
  (let ((h (make-hash-table :test 'equal)))
    (dolist (e (grammar-section 'keywords) h)
      (setf (gethash (second e) h) (kind-index (first e))))))

(defparameter *symbol-table*
  (let ((v (make-array 256 :initial-element nil)) (seen nil))
    ;; By first byte: (BYTES . KIND) in the grammar's order, the first
    ;; entry for each text.
    (dolist (e (grammar-section 'symbols))
      (unless (member (second e) seen :test #'string=)
        (push (second e) seen)
        (let ((b (bytes (second e))))
          (setf (aref v (aref b 0))
                (append (aref v (aref b 0)) (list (cons b (kind-index (first e)))))))))
    v))

(defparameter *newline-kinds*
  (loop for (from to) in (grammar-section 'newline-tokens)
        collect (cons (kind-index from) (kind-index to))))

(defstruct (toks (:constructor make-toks (kinds values lines newlines count)))
  (kinds nil :type simple-vector) (values nil :type simple-vector)
  (lines nil :type simple-vector) (newlines nil :type simple-vector)
  (count 0 :type fixnum))

(defun utf8-encode (c)
  (cond ((< c #x80) (list c))
        ((< c #x800) (list (logior #xc0 (ash c -6)) (logior #x80 (logand c 63))))
        ((< c #x10000) (list (logior #xe0 (ash c -12)) (logior #x80 (logand (ash c -6) 63))
                             (logior #x80 (logand c 63))))
        (t (list (logior #xf0 (ash c -18)) (logior #x80 (logand (ash c -12) 63))
                 (logior #x80 (logand (ash c -6) 63)) (logior #x80 (logand c 63))))))

(defun strip-triple-quoted (v)
  "Pony's rules for a triple-quoted string: if it begins with a newline,
drop that and the indentation common to its lines."
  (let ((nl (position 10 v)))
    (if (or (null nl) (find-if-not (lambda (c) (member c '(32 9 13))) v :end nl))
        v
        (let ((lines nil) (i (1+ nl)))
          (loop (let ((e (or (position 10 v :start i) (length v))))
                  (push (subseq v i e) lines)
                  (when (= e (length v)) (return))
                  (setf i (1+ e))))
          (setf lines (nreverse lines))
          (let ((indent (loop for l in lines
                              for p = (position-if-not (lambda (c) (member c '(32 9))) l)
                              when p minimize p into m and count t into n
                              finally (return (if (plusp n) m 0)))))
            (let ((out (loop for (l . more) on lines
                             append (coerce (subseq l (min indent (length l))) 'list)
                             when more collect 10)))
              (coerce out 'octets)))))))

(defun lex (src)
  "The tokens of the bytes SRC."
  (declare (type octets src) (optimize (speed 1) (safety 1)))
  (let* ((n (length src)) (i 0) (line 1) (nl t) (symnl t)
         (cap (max 64 (ash n -2)))
         (kinds (make-array cap)) (vals (make-array cap))
         (lines (make-array cap)) (nls (make-array cap)) (count 0))
    (declare (type fixnum n i line cap count)
             (type simple-vector kinds vals lines nls))
    (labels
        ((at (j) (declare (type fixnum j)) (if (< j n) (aref src j) 0))
         (oops (fmt &rest args)
           (error 'pony-syntax-error :line line :text (apply #'format nil fmt args)))
         (emit (kind value start-line)
           (when (= count cap)
             (let ((c2 (* 2 cap)))
               (flet ((grow (v) (replace (make-array c2) v)))
                 (setf kinds (grow kinds) vals (grow vals) lines (grow lines) nls (grow nls)
                       cap c2))))
           (setf (svref kinds count) kind (svref vals count) value
                 (svref lines count) start-line (svref nls count) nl
                 nl nil symnl nil)
           (incf count))
         (fits (v) (when (>= v (ash 1 128)) (oops "overflow in numeric literal")))
         (digitp (c) (<= 48 c 57))
         (idstart (c) (or (<= 97 c 122) (<= 65 c 90) (= c 95)))
         (hexv (c) (cond ((<= 48 c 57) (- c 48)) ((<= 97 c 102) (- c 87)) ((<= 65 c 70) (- c 55))))
         (hex (k)
           (let ((v 0))
             (dotimes (j k v)
               (setf v (+ (* v 16) (hexv (if (hexv (at i)) (at i) (oops "invalid escape sequence")))))
               (incf i))))
         (escape ()
           ;; After the backslash: the bytes it stands for.
           (let ((c (code-char (at i))))
             (incf i)
             (case c
               (#\n '(10)) (#\t '(9)) (#\r '(13)) (#\0 '(0)) (#\a '(7)) (#\b '(8))
               (#\f '(12)) (#\v '(11)) (#\e '(27)) (#\\ '(92)) (#\" '(34)) (#\' '(39))
               (#\x (list (hex 2)))
               (#\u (utf8-encode (hex 4)))
               (#\U (utf8-encode (hex 6)))
               (t (oops "Invalid escape sequence \"\\~a\"" c)))))
         (count-lines (from to)
           (loop for j from from below to when (= (aref src j) 10) do (incf line)))
         (space ()
           (loop
             (let ((c (at i)))
               (cond
                 ((>= i n) (return))
                 ((= c 10) (incf i) (incf line) (setf nl t symnl t))
                 ((or (= c 32) (= c 9) (= c 13) (= c 12)) (incf i))
                 ((and (= c 47) (= (at (1+ i)) 47))
                  (setf i (or (position 10 src :start i) n)))
                 ((and (= c 47) (= (at (1+ i)) 42))
                  (let ((depth 0))
                    (loop
                      (cond ((>= i n) (oops "unterminated comment"))
                            ((and (= (at i) 47) (= (at (1+ i)) 42)) (incf depth) (incf i 2))
                            ((and (= (at i) 42) (= (at (1+ i)) 47))
                             (decf depth) (incf i 2) (when (= depth 0) (return)))
                            (t (when (= (at i) 10) (incf line)) (incf i))))
                    (setf symnl nil)))
                 (t (return))))))
         (str ()
           (let ((start-line line))
             (if (and (= (at (+ i 1)) 34) (= (at (+ i 2)) 34))
                 (let* ((s (+ i 3))
                        (e (or (search #(34 34 34) src :start2 (min s n))
                               (oops "unterminated string"))))
                   (loop while (= (at (+ e 3)) 34) do (incf e))
                   (count-lines s e)
                   (setf i (+ e 3))
                   (emit (k tk_string) (coerce (strip-triple-quoted (subseq src s e)) 'octets)
                         start-line))
                 (let ((out nil))
                   (incf i)
                   (loop
                     (when (>= i n) (oops "unterminated string"))
                     (let ((c (at i)))
                       (incf i)
                       (cond ((= c 34) (return))
                             ((= c 92) (dolist (b (escape)) (push b out)))
                             (t (when (= c 10) (incf line)) (push c out)))))
                   (emit (k tk_string) (coerce (nreverse out) 'octets) start-line)))))
         (chr ()
           (let ((v 0) (start-line line))
             (incf i)
             (when (= (at i) 39) (oops "empty character literal"))
             (loop
               (when (>= i n) (oops "unterminated character literal"))
               (let ((c (at i)))
                 (cond ((= c 39) (incf i) (return))
                       ((= c 92) (incf i)
                        (dolist (b (escape)) (setf v (+ (* v 256) b))))
                       ((< c 128) (incf i) (setf v (+ (* v 256) c)))
                       (t (let* ((len (cond ((>= c #xf0) 4) ((>= c #xe0) 3) (t 2)))
                                 (cp (logand c (ecase len (4 7) (3 15) (2 31)))))
                            (loop for j from 1 below len
                                  do (setf cp (logior (ash cp 6) (logand 63 (at (+ i j))))))
                            (incf i len)
                            (setf v (+ (* v (if (> cp 255) #x1000000 256)) cp)))))))
             (emit (k tk_int) v start-line)))
         (num ()
           (let ((v 0) (start-line line))
             (flet ((digits (radix)
                      (loop for c = (at i) for d = (hexv c)
                            while (or (= c 95) (and d (< d radix)))
                            do (unless (= c 95) (setf v (+ (* v radix) d)))
                               (incf i))))
               (cond
                 ((and (= (at i) 48) (member (at (1+ i)) '(120 88)))
                  (incf i 2) (digits 16) (fits v) (emit (k tk_int) v start-line))
                 ((and (= (at i) 48) (member (at (1+ i)) '(98 66)))
                  (incf i 2) (digits 2) (fits v) (emit (k tk_int) v start-line))
                 (t
                  (digits 10)
                  (let ((scale 0) (float nil))
                    (when (and (= (at i) 46) (digitp (at (1+ i))))
                      (setf float t)
                      (incf i)
                      (loop for c = (at i) while (or (digitp c) (= c 95))
                            do (unless (= c 95) (setf v (+ (* v 10) (- c 48))) (decf scale))
                               (incf i)))
                    (when (and (member (at i) '(101 69))
                               (or (digitp (at (1+ i)))
                                   (and (member (at (1+ i)) '(43 45)) (digitp (at (+ i 2))))))
                      (setf float t)
                      (incf i)
                      (let ((neg nil) (e 0))
                        (case (at i) (43 (incf i)) (45 (setf neg t) (incf i)))
                        (loop for c = (at i) while (or (digitp c) (= c 95))
                              do (unless (= c 95) (setf e (+ (* e 10) (- c 48)))) (incf i))
                        (incf scale (if neg (- e) e))))
                    (unless float (fits v))
                    (if float
                        (emit (k tk_float) (* v (expt 10 scale)) start-line)
                        (emit (k tk_int) v start-line))))))))
         (word ()
           (let ((s i))
             (loop for c = (at i) while (or (idstart c) (digitp c)) do (incf i))
             (loop while (= (at i) 39) do (incf i))
             (let* ((text (let ((r (make-string (- i s) :element-type 'base-char)))
                            (loop for j from s below i for q from 0
                                  do (setf (char r q) (code-char (aref src j))))
                            r))
                    (kw (gethash text *keyword-table*)))
               (emit (or kw (k tk_id)) (if kw nil (intern text :cl-shanks.id)) line))))
         (sym ()
           (loop for (b . kind) in (aref *symbol-table* (at i))
                 do (when (loop for j from 0 below (length (the octets b))
                                always (= (at (+ i j)) (aref (the octets b) j)))
                      (incf i (length (the octets b)))
                      (let ((new (and symnl (cdr (assoc kind *newline-kinds*)))))
                        (emit (or new kind) nil line))
                      (return))
                 finally (oops "unexpected character ~a" (code-char (at i))))))
      (loop
        (space)
        (when (>= i n) (return))
        (let ((c (at i)))
          (cond ((idstart c) (word))
                ((digitp c) (num))
                ((= c 34) (str))
                ((= c 39) (chr))
                ((and (= c 35) (<= 97 (at (1+ i)) 122))
                 (let* ((e (loop for j from (1+ i) while (idstart (at j)) finally (return j)))
                        (kw (gethash (octets-string src i e) *keyword-table*)))
                   (if kw (progn (setf i e) (emit kw nil line)) (sym))))
                (t (sym)))))
      (setf nl t)
      (emit (k tk_eof) nil line)
      (make-toks kinds vals lines nls count))))
