;;;; runtime.lisp --- Pony values, dispatch, pointers, strings, actors.
;;;;
;;;; Values, where their static type is a number's: a raw Lisp number.
;;;; Anywhere else ("dyn"), a value says what it is:
;;;;
;;;;   an object      #(DESC FIELD...), a simple-vector
;;;;   a tuple        #(+TUP+ ELEM...), its elements dyn
;;;;   Bool           t, nil
;;;;   USize          an integer
;;;;   U8             a character
;;;;   F64, F32       a double-float, a single-float
;;;;   other numbers  #(DESC NUMBER)
;;;;
;;;; A Pointer[A] (never dyn, as in Pony) is 0 if null, or the vector
;;;; itself, or a PPTR into one: bytes for Pointer[U8], a simple-vector
;;;; of values otherwise.  So Array and String are the standard
;;;; library's own classes, their hot methods in Lisp (natives.lisp).
;;;;
;;;; `error' is the value +ERR+ returned: a partial call checks for it.

(in-package :cl-shanks)

(defmacro +err+ () ''%error)

(defstruct (desc (:constructor make-desc (ty name vt)))
  (ty nil) (name nil) (vt nil :type simple-vector) (const nil))
(defmethod print-object ((d desc) s) (format s "#<desc ~a>" (desc-name d)))

(defglob *vt-size* 1024)
(defglob *vt-count* 0)
(defglob *descs* nil)
(defglob *selectors* (make-array 0 :adjustable t :fill-pointer t))
(declaim (type fixnum *vt-size* *vt-count*))

(defun new-desc (ty name)
  (let ((v (make-array *vt-size* :initial-element 0)))
    (dotimes (i *vt-count*) (setf (svref v i) (aref *selectors* i)))
    (let ((d (make-desc ty name v))) (push d *descs*) d)))

(defglob +tup+ (new-desc nil "tuple"))

(defun new-slot (default)
  "A new index in every descriptor's table, holding DEFAULT."
  (let ((i *vt-count*))
    (when (= i *vt-size*)
      (setf *vt-size* (* 2 *vt-size*))
      (dolist (d *descs*)
        (setf (desc-vt d) (replace (make-array *vt-size* :initial-element 0) (desc-vt d)))))
    (vector-push-extend default *selectors*)
    (dolist (d *descs*) (setf (svref (desc-vt d) i) default))
    (incf *vt-count*)
    i))

(defun desc-for (nom)
  (or (nom-desc nom) (setf (nom-desc nom) (new-desc nom (tyname nom)))))

(defstruct (pptr (:constructor make-pptr (vec off))) vec (off 0 :type index))

(declaim (inline desc-of))
(defun slow-desc-of (x)
  (typecase x
    (integer (desc-for (bt "USize")))
    (character (desc-for (bt "U8")))
    ((member t nil) (desc-for (bt "Bool")))
    (double-float (desc-for (bt "F64")))
    (single-float (desc-for (bt "F32")))
    (t (error "not a Pony value: ~s" x))))
(defun desc-of (x)
  (the desc (if (simple-vector-p x) (svref x 0) (slow-desc-of x))))

;;; Numbers

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun num-bits (kind) (third (assoc kind *numbers*)))
  (defun num-sign (kind) (fourth (assoc kind *numbers*)))
  (defun float-kind-p (kind) (or (eq kind :f32) (eq kind :f64)))
  (defun rep-type (kind)
    "The Lisp type of the raw representation KIND."
    (case kind
      (:f64 'double-float) (:f32 'single-float) ((:bool :dyn :ptr) t)
      (t (if (num-sign kind) `(signed-byte ,(num-bits kind)) `(unsigned-byte ,(num-bits kind)))))))

(defparameter *kind-types* (make-hash-table))
(defun kind-type (kind)
  "The Pony type of the number kind KIND."
  (or (gethash kind *kind-types*)
      (setf (gethash kind *kind-types*)
            (if (eq kind :bool) (builtin-type "Bool")
                (builtin-type (second (assoc kind *numbers*)))))))

(defun box-form (form kind)
  (case kind
    ((:usize :f64 :f32 :bool :dyn) form)
    (:u8 (if (integerp form) (code-char form) `(code-char (the (unsigned-byte 8) ,form))))
    (t (if (integerp form) `',(vector (desc-for (kind-type kind)) form)
           `(vector ',(desc-for (kind-type kind)) ,form)))))
(defun unbox-form (form kind)
  (case kind
    ((:bool :dyn) form)
    ((:usize :f64 :f32) `(truly-the ,(rep-type kind) ,form))
    (:u8 `(truly-the (unsigned-byte 8) (char-code (truly-the character ,form))))
    (t `(truly-the ,(rep-type kind) (svref (truly-the simple-vector ,form) 1)))))
(defun box (x kind)
  (case kind
    ((:usize :f64 :f32 :bool :dyn) x)
    (:u8 (code-char x))
    (t (vector (desc-for (kind-type kind)) x))))
(defun unbox (x)
  (cond ((characterp x) (char-code x)) ((simple-vector-p x) (svref x 1)) (t x)))

;;; Pointers

(defun ptr-parts (p) (if (pptr-p p) (values (pptr-vec p) (pptr-off p)) (values p 0)))

(defun ptr-offset (p n)
  (declare (optimize (speed 1) (safety 0)) (type (unsigned-byte 64) n))
  (cond ((= n 0) p)
        ((pptr-p p) (make-pptr (pptr-vec p) (logand (+ (pptr-off p) n) most-positive-fixnum)))
        ((eql p 0) 0)
        (t (make-pptr p n))))

(defun slow-u8-ref (p i)
  (multiple-value-bind (v o) (ptr-parts p)
    (let ((j (+ o i)))
      (cond ((typep v 'octets) (if (< j (length v)) (aref v j) 0))
            ((eql v 0) (error "null pointer read"))
            (t (logand 255 (unbox (svref v j))))))))
(defun slow-u8-set (p i x)
  (multiple-value-bind (v o) (ptr-parts p)
    (if (typep v 'octets) (setf (aref v (+ o i)) x) (setf (svref v (+ o i)) x))))

(defun slow-ref (p i kind)
  "Element I of the pointer P to the number KIND (or :dyn): from bytes, if
that is what it points to (Array[U8].read_u32 and the like)."
  (multiple-value-bind (v o) (ptr-parts p)
    (if (typep v 'octets)
        (let* ((bits (num-bits kind)) (n (ash bits -3)) (x 0) (j (+ o (* i n))))
          (dotimes (q n) (setf x (logior x (ash (aref v (+ j q)) (* 8 q)))))
          (case kind
            (:f64 (sb-kernel:make-double-float (sb-c::mask-signed-field 32 (ash x -32)) (ldb (byte 32 0) x)))
            (:f32 (sb-kernel:make-single-float (sb-c::mask-signed-field 32 x)))
            (t (if (num-sign kind) (sb-c::mask-signed-field bits x) x))))
        (svref v (+ o i)))))
(defun slow-set (p i x kind)
  (multiple-value-bind (v o) (ptr-parts p)
    (if (typep v 'octets)
        (let* ((bits (num-bits kind)) (n (ash bits -3)) (j (+ o (* i n)))
               (x (case kind
                    (:f64 (logior (ash (ldb (byte 32 0) (sb-kernel:double-float-high-bits x)) 32)
                                  (sb-kernel:double-float-low-bits x)))
                    (:f32 (ldb (byte 32 0) (sb-kernel:single-float-bits x)))
                    (t x))))
          (dotimes (q n) (setf (aref v (+ j q)) (ldb (byte 8 (* 8 q)) x))))
        (setf (svref v (+ o i)) x))))

(defun byte-kind-p (kind) (eq kind :u8))

(defun ptr-ref-form (p i kind)
  "P and I are variables or constants."
  (if (eq kind :u8)
      `(if (typep ,p 'octets) (aref (truly-the octets ,p) (truly-the index ,i))
           (truly-the (unsigned-byte 8) (slow-u8-ref ,p ,i)))
      `(truly-the ,(rep-type kind)
                  (if (simple-vector-p ,p) (svref (truly-the simple-vector ,p) (truly-the index ,i))
                      (slow-ref ,p ,i ',kind)))))
(defun ptr-set-form (p i x kind)
  (if (eq kind :u8)
      `(if (typep ,p 'octets) (setf (aref (truly-the octets ,p) (truly-the index ,i)) ,x)
           (slow-u8-set ,p ,i ,x))
      `(if (simple-vector-p ,p) (setf (svref (truly-the simple-vector ,p) (truly-the index ,i)) ,x)
           (slow-set ,p ,i ,x ',kind))))

(declaim (inline make-octets))
(defun make-octets (n) (make-array (the index n) :element-type '(unsigned-byte 8)))

(defun copy-elements (from to n)
  "Copy N elements between the pointers FROM and TO, which may overlap."
  (declare (type fixnum n) (optimize (speed 1) (safety 0)))
  (when (> n 0)
    (multiple-value-bind (v o) (ptr-parts from)
      (multiple-value-bind (w q) (ptr-parts to)
        (declare (type index o q))
        (cond ((and (typep v 'octets) (typep w 'octets))
               (replace (the octets w) (the octets v) :start1 q :start2 o :end2 (+ o n)))
              ((and (simple-vector-p v) (simple-vector-p w))
               (replace (the simple-vector w) (the simple-vector v) :start1 q :start2 o :end2 (+ o n)))
              (t (error "copy between unlike pointers"))))))
  to)

(defun ptr-realloc (p len copy kind)
  (declare (type fixnum len copy) (optimize (speed 1) (safety 0)))
  (let ((new (if (eq kind :u8) (make-octets len) (make-array len :initial-element 0))))
    (unless (eql p 0)
      (if (eq kind :u8)
          (if (typep p 'octets) (replace (the octets new) (the octets p) :end2 (min copy (length (the octets p))))
              (copy-elements p new copy))
          (if (simple-vector-p p) (replace (the simple-vector new) (the simple-vector p) :end2 (min copy (length (the simple-vector p))))
              (copy-elements p new copy))))
    new))

(defvar *addresses* (make-hash-table :test 'eq :weakness :key))
(defvar *next-address* #x7f0000001000)
(defun address-of (x)
  "A number that stays X's own, as an address would be."
  (or (gethash x *addresses*)
      (setf (gethash x *addresses*) (incf *next-address* 64))))
(defun ptr-address (p)
  (cond ((integerp p) p)
        ((pptr-p p) (+ (address-of (pptr-vec p)) (pptr-off p)))
        (t (address-of p))))
(defun ptr-eq (a b)
  (or (eql a b)
      (multiple-value-bind (v o) (ptr-parts a)
        (multiple-value-bind (w q) (ptr-parts b) (and (eq v w) (not (eql v 0)) (= o q))))))

(defun digest (x)
  "digestof X, for a dyn value."
  (cond ((integerp x) x) ((characterp x) (char-code x)) ((eq x t) 1) ((eq x nil) 0)
        ((typep x 'double-float) (logior (ash (ldb (byte 32 0) (sb-kernel:double-float-high-bits x)) 32)
                                         (sb-kernel:double-float-low-bits x)))
        ((typep x 'single-float) (ldb (byte 32 0) (sb-kernel:single-float-bits x)))
        ((eq (svref x 0) +tup+)
         (let ((h 0)) (loop for i from 1 below (length x) do (setf h (logxor h (digest (svref x i))))) h))
        ((and (desc-ty (svref x 0)) (ent-num (nom-ent (desc-ty (svref x 0)))))
         (ldb (byte 64 0) (logxor (svref x 1) (ash (svref x 1) -64))))
        (t (address-of x))))

(defun same (a b)
  "a is b, for dyn values."
  (or (eq a b)
      (cond ((simple-vector-p a)
             (and (simple-vector-p b)
                  (let ((d (svref a 0)))
                    (and (eq d (svref b 0))
                         (cond ((eq d +tup+)
                                (and (= (length a) (length b))
                                     (loop for i from 1 below (length a) always (same (svref a i) (svref b i)))))
                               ((ent-num (nom-ent (desc-ty d))) (eql (svref a 1) (svref b 1))))))))
            ((floatp a) (and (floatp b) (eql (float-precision a) (float-precision b)) (= a b)))
            (t (eql a b)))))

;;; Strings: objects of the class String, #(DESC _size _alloc _ptr)

(defmacro str-size (s) `(truly-the index (svref (truly-the simple-vector ,s) 1)))
(defmacro str-alloc (s) `(truly-the (unsigned-byte 62) (svref (truly-the simple-vector ,s) 2)))
(defmacro str-ptr (s) `(svref (truly-the simple-vector ,s) 3))

(declaim (inline make-str))
(defglob *string-desc* nil)
(defun make-str (octets size)
  "A String of the first SIZE of OCTETS, which it keeps (a NUL after them)."
  (vector *string-desc* size (length (the octets octets)) octets))

(defun str-from-octets (v)
  (let ((d (make-octets (1+ (length v))))) (replace d v) (setf (aref d (length v)) 0)
    (make-str d (length v))))
(defun lisp-str (s) (str-from-octets (bytes s)))
(defun str-octets (s)
  "The bytes of the String (or Array[U8]) S, copied."
  (let ((v (make-octets (str-size s)))) (copy-elements (str-ptr s) v (str-size s)) v))
(defun str-lisp (s) (octets-string (str-octets s)))

(defvar *literals* (make-hash-table :test 'equalp))
(defun string-literal (v)
  "The String for a literal's bytes: one object for equal literals."
  (or (gethash v *literals*) (setf (gethash v *literals*) (str-from-octets v))))

(defun octets-equal (v o w q n)
  (declare (type octets v w) (type index o q n) (optimize (speed 3) (safety 0)))
  (let ((i 0))
    (declare (type index i))
    (loop while (<= (+ i 8) n)
          do (unless (= (sb-sys:with-pinned-objects (v) (sb-sys:sap-ref-64 (sb-sys:vector-sap v) (+ o i)))
                        (sb-sys:with-pinned-objects (w) (sb-sys:sap-ref-64 (sb-sys:vector-sap w) (+ q i))))
               (return-from octets-equal nil))
             (incf i 8))
    (loop while (< i n)
          do (unless (= (aref v (+ o i)) (aref w (+ q i))) (return-from octets-equal nil))
             (incf i))
    t))

(defun bytes-same (a b n)
  "Are the first N bytes at the pointers A and B the same?"
  (declare (type index n) (optimize (speed 3) (safety 0)))
  (if (and (typep a 'octets) (typep b 'octets))
      (octets-equal a 0 b 0 n)
      (or (= n 0)
          (multiple-value-bind (v o) (ptr-parts a)
            (multiple-value-bind (w q) (ptr-parts b)
              (octets-equal v o w q n))))))

(declaim (inline str-eq))
(defun str-eq (a b)
  (or (eq a b)
      (and (= (str-size a) (str-size b))
           (bytes-same (str-ptr a) (str-ptr b) (str-size a)))))

(defun str-compare (a b)
  "-1, 0 or 1."
  (declare (optimize (speed 1) (safety 0)))
  (multiple-value-bind (v o) (ptr-parts (str-ptr a))
    (multiple-value-bind (w q) (ptr-parts (str-ptr b))
      (declare (type octets v w) (type index o q))
      (let* ((n (str-size a)) (m (str-size b)) (k (min n m)))
        (dotimes (i k (cond ((< n m) -1) ((> n m) 1) (t 0)))
          (let ((x (aref v (+ o i))) (y (aref w (+ q i))))
            (cond ((< x y) (return -1)) ((> x y) (return 1)))))))))

(defun str-concat (a b)
  (declare (optimize (speed 1) (safety 0)))
  (let* ((n (str-size a)) (m (str-size b)) (v (make-octets (+ n m 1))) (q (str-ptr b)))
    (copy-elements (str-ptr a) v n)
    (if (typep q 'octets) (replace v q :start1 n :end2 m) (copy-elements q (make-pptr v n) m))
    (setf (aref v (+ n m)) 0)
    (make-str v (+ n m))))

(declaim (inline pow2-ceiling))
(defun pow2-ceiling (n) (declare (type index n)) (if (<= n 1) 1 (ash 1 (integer-length (1- n)))))

(defun str-reserve (s len)
  "String.reserve: room for LEN bytes and a NUL."
  (declare (type index len) (optimize (speed 1) (safety 0)))
  (when (<= (str-alloc s) len)
    (let ((alloc (max 32 (pow2-ceiling (1+ len)))))
      (declare (type index alloc))
      (setf (str-ptr s) (ptr-realloc (str-ptr s) alloc (str-size s) :u8)
            (svref s 2) alloc)))
  nil)

(defun str-push (s c)
  (declare (type (unsigned-byte 8) c) (type simple-vector s) (optimize (speed 1) (safety 0)))
  (let ((n (str-size s)))
    (str-reserve s (1+ n))
    (let ((p (str-ptr s)))
      (if (typep p 'octets) (setf (aref p n) c (aref p (1+ n)) 0)
          (progn (slow-u8-set p n c) (slow-u8-set p (1+ n) 0))))
    (setf (svref s 1) (1+ n))
    nil))

(defun str-append (s ptr n)
  "Append N bytes at PTR to the String S."
  (declare (type index n) (type simple-vector s) (optimize (speed 1) (safety 0)))
  (let ((size (str-size s)))
    (str-reserve s (+ size n))
    (let ((p (str-ptr s)))
      (if (and (typep p 'octets) (typep ptr 'octets))
          (progn (replace p ptr :start1 size :end2 n) (setf (aref p (+ size n)) 0))
          (progn (copy-elements ptr (ptr-offset p size) n) (slow-u8-set p (+ size n) 0))))
    (setf (svref s 1) (+ size n))
    nil))

(defun str-clone (s)
  (let* ((n (str-size s)) (v (make-octets (1+ n))))
    (copy-elements (str-ptr s) v n) (setf (aref v n) 0)
    (make-str v n)))

(defun str-sub (s from n)
  "N bytes of S from FROM, as a new String."
  (declare (type index from n) (optimize (speed 1) (safety 0)))
  (let ((v (make-octets (1+ n))) (p (str-ptr s)))
    (if (typep p 'octets) (replace v p :start2 from :end2 (+ from n))
        (copy-elements (ptr-offset p from) v n))
    (setf (aref v n) 0)
    (make-str v n)))

(defun offset-to-index (s i)
  (declare (type (signed-byte 64) i))
  (if (< i 0) (ldb (byte 64 0) (+ i (str-size s))) i))

(defun str-substring (s from to)
  (declare (type (signed-byte 64) from to))
  (let ((start (offset-to-index s from)) (end (min (offset-to-index s to) (str-size s))))
    (if (< start end) (str-sub s start (- end start)) (str-sub s 0 0))))

(defun str-at (s that offset)
  "String.at: does THAT come at OFFSET?"
  (declare (type (signed-byte 64) offset) (optimize (speed 1) (safety 0)))
  (let ((i (offset-to-index s offset)) (n (str-size that)))
    (declare (type (unsigned-byte 64) i))
    (and (<= i (str-size s)) (<= (+ i n) (str-size s))
         (let ((p (str-ptr s)) (q (str-ptr that)))
           (if (and (typep p 'octets) (typep q 'octets))
               (octets-equal p i q 0 n)
               (bytes-same (ptr-offset p i) q n))))))

(defun decimal-octets (n)
  (declare (type integer n))
  (let ((neg (< n 0)) (n (abs n)))
    (let* ((buf (make-octets 48)) (i 48))
      (declare (dynamic-extent buf))
      (if (typep n '(unsigned-byte 62))
          (let ((n n)) (declare (type (unsigned-byte 62) n) (optimize (speed 1) (safety 0)))
            (loop (multiple-value-bind (q r) (truncate n 10)
                    (setf (aref buf (decf i)) (+ 48 r) n q)
                    (when (= n 0) (return)))))
          (loop (multiple-value-bind (q r) (truncate n 10)
                  (setf (aref buf (decf i)) (+ 48 r) n q)
                  (when (= n 0) (return)))))
      (when neg (setf (aref buf (decf i)) 45))
      (let ((v (make-octets (- 49 i)))) (replace v buf :start2 i) (setf (aref v (- 48 i)) 0)
        v))))
(defun int-str (n) (let ((v (decimal-octets n))) (make-str v (1- (length v)))))

;;; Hashing: ponyc's SipHash-2-4 with its fixed key

(defmacro u64+ (a b) `(logand (+ ,a ,b) #xffffffffffffffff))
(defmacro rotl64 (x n) `(logior (logand (ash ,x ,n) #xffffffffffffffff) (ash ,x ,(- n 64))))
(defmacro sip-round ()
  `(setf v0 (u64+ v0 v1) v1 (rotl64 v1 13) v1 (logxor v1 v0) v0 (rotl64 v0 32)
         v2 (u64+ v2 v3) v3 (rotl64 v3 16) v3 (logxor v3 v2)
         v0 (u64+ v0 v3) v3 (rotl64 v3 21) v3 (logxor v3 v0)
         v2 (u64+ v2 v1) v1 (rotl64 v1 17) v1 (logxor v1 v2) v2 (rotl64 v2 32)))

(declaim (inline hash-octets fnv-octets hash-block sip-block))
(defun hash-octets (v o n)
  (declare (type octets v) (type index o n) (optimize (speed 3) (safety 0)))
  (let* ((k0 #x8A109C6B22D309FE) (k1 #x9F923FCCB57235E1)
         (v0 (logxor k0 #x736f6d6570736575)) (v1 (logxor k1 #x646f72616e646f6d))
         (v2 (logxor k0 #x6c7967656e657261)) (v3 (logxor k1 #x7465646279746573))
         (b (logand (ash n 56) #xffffffffffffffff)) (i 0) (end (logandc2 n 7)))
    (declare (type (unsigned-byte 64) v0 v1 v2 v3 b) (type index i end))
    (loop while (< i end)
          do (let ((m (sb-sys:with-pinned-objects (v) (sb-sys:sap-ref-64 (sb-sys:vector-sap v) (+ o i)))))
               (setf v3 (logxor v3 m)) (sip-round) (sip-round) (setf v0 (logxor v0 m)))
             (incf i 8))
    (let ((sh 0)) (declare (type (integer 0 64) sh))
      (loop while (< i n)
            do (setf b (logior b (logand (ash (aref v (+ o i)) (truly-the (integer 0 56) sh)) #xffffffffffffffff)))
               (incf i) (incf sh 8)))
    (setf v3 (logxor v3 b)) (sip-round) (sip-round) (setf v0 (logxor v0 b))
    (setf v2 (logxor v2 #xff)) (sip-round) (sip-round) (sip-round) (sip-round)
    (logxor (logxor v0 v1) (logxor v2 v3))))

(defun fnv-octets (v o n)
  "FNV-1a, which hoof's runtime hashes strings by."
  (declare (type octets v) (type index o n) (optimize (speed 3) (safety 0)))
  (let ((h #xcbf29ce484222325))
    (declare (type (unsigned-byte 64) h))
    (loop for i of-type index from o below (+ o n)
          do (setf h (logand (* (logxor h (aref v i)) #x100000001b3) #xffffffffffffffff)))
    h))

(defglob *fnv* nil)

(defun hash-block (p n)
  (declare (type index n))
  (if *fnv*
      (if (= n 0) #xcbf29ce484222325
          (multiple-value-bind (v o) (ptr-parts p) (fnv-octets v o n)))
      (sip-block p n)))
(defun sip-block (p n)
  (declare (type index n))
  (if (typep p 'octets) (hash-octets p 0 n)
      (if (= n 0) (hash-octets (load-time-value (make-octets 0)) 0 0)
          (multiple-value-bind (v o) (ptr-parts p) (hash-octets v o n)))))

(defmacro mix64 (x)
  "Real.hash64's mixing.  A macro, so that the result stays in a register."
  `(let ((x ,x))
     (declare (type (unsigned-byte 64) x))
     (macrolet ((shl (x n) `(logand (ash ,x ,n) #xffffffffffffffff)))
       (setq x (u64+ (logxor x #xffffffffffffffff) (shl x 21)))
       (setq x (logxor x (ash x -24)))
       (setq x (u64+ (u64+ x (shl x 3)) (shl x 8)))
       (setq x (logxor x (ash x -14)))
       (setq x (u64+ (u64+ x (shl x 2)) (shl x 4)))
       (setq x (logxor x (ash x -28)))
       (u64+ x (shl x 31)))))

(defun hash-halves (p n)
  "HASH-BLOCK's high and low 32 bits: two fixnums, where one 64-bit
number returned would usually be a bignum."
  (declare (optimize (speed 1) (safety 0)))
  (let ((h (hash-block p n))) (declare (type (unsigned-byte 64) h)) (values (ash h -32) (logand h #xffffffff))))
(defmacro hash-value (p n)
  `(multiple-value-bind (h l) (hash-halves ,p ,n)
     (logior (logand (ash (truly-the (unsigned-byte 32) h) 32) #xffffffffffffffff) (truly-the (unsigned-byte 32) l))))

;;; Actors: one queue of messages, in order.  (One of the schedules
;;; Pony allows, as Shanks: no parallelism.)

(defglob *queue* (list nil))
(defglob *queue-tail* *queue*)
(declaim (type cons *queue* *queue-tail*))
(defglob *exit-code* 0)

(defun enqueue (fn args)
  (let ((c (list (cons fn args)))) (setf (cdr *queue-tail*) c *queue-tail* c) nil))

(defglob *idle-hooks* nil)

(defun run-queue ()
  (loop
    (loop while (cdr *queue*)
          do (let ((m (cadr *queue*)))
               (setf (car *queue*) nil *queue* (cdr *queue*) (car *queue*) nil)
               (apply (the function (car m)) (cdr m))))
    ;; Nothing to do: input or timers may bring more.
    (unless (some #'funcall *idle-hooks*) (return))))
