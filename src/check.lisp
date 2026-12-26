;;;; check.lisp --- Checking a program before it runs.

(in-package :cl-shanks)

(defvar *check-time* 0)
(defun checked-ok (path)
  "Check the program at PATH, and print what is wrong with it."
  (let ((start (get-internal-real-time)) (cwd (as-dir (sb-posix:getcwd))) (full nil))
    (setf full (if (char= (char path 0) #\/) path (concatenate 'string cwd path)))
    (unless (probe-file (sb-ext:parse-native-namestring full)) (cfail "couldn't locate this path: ~a" full))
    (let ((errors (cl-shanks.check::check-program full)))
      (setf *check-time* (- (get-internal-real-time) start))
      (dolist (e errors)
        (destructuring-bind (file line text pass) e
          (declare (ignore pass))
          (format *error-output* "~a:~a: ~a~%" (if (and (> (length file) (length cwd)) (string= cwd file :end2 (length cwd))) (subseq file (length cwd)) file) line text)))
      (null errors))))
