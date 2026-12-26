;;;; build.lisp --- Compile cl-shanks and save it as an executable.
;;;; sbcl --script-like: sbcl --non-interactive --load src/build.lisp OUTPUT

(require :sb-posix)
(defpackage :cl-shanks.id (:use))
(defpackage :cl-shanks (:use :cl) (:import-from :sb-ext #:truly-the))
(defparameter cl-shanks::*top*
  (merge-pathnames "../" (make-pathname :name nil :type nil :defaults (truename *load-truename*))))
(setf cl-shanks::*top* (truename cl-shanks::*top*))
(declaim (sb-ext:muffle-conditions sb-ext:compiler-note))
(let ((out (merge-pathnames "build/" cl-shanks::*top*)))
  (ensure-directories-exist out)
  (dolist (f '("lexer" "grammar" "types" "runtime" "compile" "natives" "rules" "tree" "host" "dump" "check" "selftest" "main"))
    (multiple-value-bind (fasl warn fail)
        (compile-file (merge-pathnames (format nil "src/~a.lisp" f) cl-shanks::*top*)
                      :output-file (merge-pathnames (format nil "~a.fasl" f) out))
      (declare (ignorable warn))
      (when (and fail (sb-posix:getenv "STRICT")) (sb-ext:exit :code 1 :abort t))
      (load fasl))
    ;; What the checker, in a package of its own, uses of the parser.
    (when (string= f "grammar")
      (do-symbols (s :cl-shanks)
        (let ((n (symbol-name s)))
          (when (or (eql (search "PN-" n) 0) (eql (search "TK_" n) 0) (eql (search "AST_FLAG" n) 0)
                    (member n '("KID" "TOKS-LINES" "TOKS-NEWLINES" "*LAST-TOKS*" "*TOP*" "PARSE-OCTETS" "READ-OCTETS" "OCTETS-STRING"
                                "TOKEN-DESC" "PONY-SYNTAX-ERROR" "ERR-ALL" "ERR-LINE" "ERR-TEXT") :test #'string=))
            (export s :cl-shanks))))
      (defpackage :cl-shanks.check (:use :cl :cl-shanks)))))
(proclaim '(optimize (speed 1) (safety 1) (debug 1)))
;; PROFILE=1 when building: runs print where the time went.
(when (sb-posix:getenv "PROFILE")
  (require :sb-sprof)
  (eval (read-from-string "(defun cl-shanks::profile-run (f)
    (sb-sprof:start-profiling :max-samples 200000 :mode :cpu :sample-interval 0.005)
    (prog1 (funcall f) (sb-sprof:stop-profiling)
      (let ((*standard-output* *error-output*)) (sb-sprof:report :type :flat :max 70))))")))
(cl-shanks::prepare-image)
(let ((out (merge-pathnames "build/cl-shanks" cl-shanks::*top*)))
  (sb-ext:save-lisp-and-die out :executable t :toplevel #'cl-shanks::toplevel :save-runtime-options :accept-runtime-options))
