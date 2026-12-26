;;;; check.lisp --- Checking a program before it runs.
;;;;
;;;; The checker is Shanks's (elisp/), which checks a program's main
;;;; package.  ponyc rejects a program for an error in any package, so
;;;; here each of the program's own packages is checked as Shanks checks
;;;; the main one; the standard library's, which come with cl-shanks,
;;;; are only read.

(in-package :cl-shanks)

(defun library-dir-p (dir)
  (#_string-prefix-p (concatenate 'string (top) "packages/") dir))

(defun own-packages (dir)
  "The directories of the program in DIR's own packages that it uses."
  (let ((seen (list dir)) (queue (list dir)) (out nil))
    (loop while queue
          do (let ((from (pop queue)))
               (dolist (f (#_shanks-source-files from))
                 (let ((m (#_shanks-check--parse-file-cached f "$main")))
                   (dolist (u (and m (#_shanks-module-uses m)))
                     (let* ((name (if (consp u) (car u) u))
                            (d (and (stringp name) (not (find #\: name)) (#_shanks-check--find-package name from))))
                       (when (and d (not (member d seen :test #'string=)) (not (library-dir-p d)))
                         (push d seen) (push d out) (setf queue (append queue (list d))))))))))
    (nreverse out)))

(defun check-program (path)
  "The errors in the program at PATH, each (FILE LINE MESSAGE)."
  (let* ((path (#_expand-file-name path)) (dirp (#_file-directory-p path)))
    (unless (#_file-exists-p path) (cfail "couldn't locate this path: ~a" path))
    (append (#_shanks-check-path path)
            (loop for d in (and dirp (own-packages (as-dir path))) append (#_shanks-check-path d)))))

(defvar *check-time* 0)
(defun checked-ok (path)
  "Check the program at PATH, and print what is wrong with it."
  (let* ((start (get-internal-real-time)) (errors (check-program path)))
    (setf *check-time* (- (get-internal-real-time) start))
    (dolist (e errors) (format *error-output* "~a~%" (#_shanks-check-format-error e)))
    (null errors)))
