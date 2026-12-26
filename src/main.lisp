;;;; main.lisp --- Running programs from the command line.

(in-package :cl-shanks)

(defvar *standard-packages*
  '("collections" "files" "time" "format" "itertools" "random" "promises" "strings" "buffered" "debug")
  "Packages parsed when the image is built.")

(defun top () (namestring *top*))

(defun prepare-checker ()
  (let ((b (concatenate 'string (top) "packages/builtin")))
    (setq #_shanks-check-builtin-directory b)
    ;; The library's sources, read into the image.
    (#_shanks-check-real-builtin)
    (dolist (p *standard-packages*)
      (dolist (f (#_directory-files (concatenate 'string (top) "packages/" p) t "\\.pony\\'"))
        (#_shanks-check--parse-file-cached f p)))))

(defun prepare-image ()
  "Load the standard library, so that programs start with it parsed."
  (let ((dir (real-dir (concatenate 'string (top) "packages"))))
    (setf *search-path* (list dir))
    (load-builtin (concatenate 'string dir "builtin/"))
    (setf *string-desc* (desc-for (bt "String")))
    (dolist (p *standard-packages*) (load-package p dir))
    (maphash (lambda (k p) (declare (ignore k)) (setf (pkg-loaded p) t)) *packages*)
    (prepare-checker)))

(defun elisp-in-image (file)
  "Load the Elisp FILE into the running image: for tests."
  (load-elisp file))

(defun split-path (s)
  (loop with start = 0 for e = (position #\: s :start start)
        for d = (subseq s start e) when (plusp (length d)) collect d while e do (setf start (1+ e))))

(defun load-program (path)
  "The main package at PATH: a directory, or one file."
  (let* ((dir (real-dir path)))
    (cond ((null dir) (cfail "couldn't locate this path: ~a" path))
          ((and (> (length path) 5) (string= ".pony" path :start2 (- (length path) 5)))
           (let* ((file (string-right-trim "/" dir)) (d (subseq file 0 (1+ (position #\/ file :from-end t))))
                  (p (make-pkg :path d :name "$main")))
             (load-module file p d) p))
          (t (load-dir dir)))))

(defun make-env-object (args)
  (let ((env (bt "Env")) (vars (map 'vector #'c-octets (sb-ext:posix-environ))))
    (funcall (mi-fn (get-mi env (first (find-method* env (id "_create"))) nil))
             (length args) (map 'vector #'c-octets args) (concatenate 'simple-vector vars #(0)))))

(defun runtime-options-stripped (args)
  "ARGS without the --pony options the runtime takes."
  (let ((out nil))
    (loop while args
          do (let ((a (pop args)))
               (cond ((string= a "--") (return (append (nreverse out) args)))
                     ((and (> (length a) 6) (string= "--pony" a :end2 6))
                      (when (and args (not (find #\= a))
                                 (not (member a '("--ponynoyield" "--ponynoblock" "--ponynopin" "--ponynoscale" "--ponypinasio"
                                                  "--ponypin" "--ponyversion" "--ponyhelp") :test #'string=)))
                        (pop args)))
                     (t (push a out))))
          finally (return (nreverse out)))))

(defun run-program (path args)
  (let* ((pkg (load-program path)) (ent (gethash (id "Main") (pkg-types pkg))))
    (unless (and ent (eq (ent-kind ent) :actor)) (cfail "the program has no actor called Main"))
    (let* ((main (nominal ent)) (env (make-env-object (cons path (runtime-options-stripped args)))))
      (funcall (mi-fn (get-mi main (first (find-method* main (id "create"))) nil)) env)
      (run-queue)
      (finish-out)
      *exit-code*)))

(defvar *times* nil)
(defun report-times (start)
  (when *times*
    (flet ((s (x) (/ x internal-time-units-per-second 1.0)))
      (format *error-output* "cl-shanks: ~,2fs, of which ~,2fs checking, ~,2fs compiling ~d methods (~,2fs typing them, ~,2fs in SBCL), ~,2fs collecting garbage~%"
              (s (- (get-internal-real-time) start)) (s *check-time*) (s (+ *compile-time* *form-time*)) *compiled* (s *form-time*) (s *compile-time*)
              (s sb-ext:*gc-run-time*)))))

(defun toplevel ()
  (sb-ext:disable-debugger)
  (let* ((stderr *error-output*) (args (rest sb-ext:*posix-argv*)) (code 1) (start (get-internal-real-time)))
    (setf *times* (sb-posix:getenv "CL_SHANKS_TIMES") *show* (sb-posix:getenv "CL_SHANKS_SHOW")
          sb-ext:*gc-run-time* 0
          *policy* (let ((p (sb-posix:getenv "CL_SHANKS_POLICY"))) (if p (let ((*package* (find-package :cl-shanks))) (read-from-string p)) *policy*))
          (sb-ext:bytes-consed-between-gcs) (* 1048576 (parse-integer (or (sb-posix:getenv "CL_SHANKS_NURSERY") "500")))
          #_default-directory (as-dir (sb-posix:getcwd))
          *fnv* (equal (sb-posix:getenv "CL_SHANKS_HASH") "fnv")
          *search-path* (append *search-path* (split-path (or (sb-posix:getenv "PONYPATH") ""))))
    (when *times* (push (lambda () (format *error-output* "gc: ~,2fs ~dMB~%" (/ sb-ext:*gc-run-time* 1000000.0) (ash (sb-kernel:dynamic-usage) -20))) sb-ext:*after-gc-hooks*))
    (handler-bind ((sb-sys:interactive-interrupt (lambda (c) (declare (ignore c)) (sb-ext:exit :code 130 :abort t))))
      (flet ((run ()
               (sb-int:with-float-traps-masked (:overflow :invalid :divide-by-zero :inexact :underflow)
                 (handler-bind
                     ((error (lambda (c)
                               (finish-out)
                               (progn (when (sb-posix:getenv "CL_SHANKS_DEBUG") (let ((*print-length* 5) (*print-level* 3)) (sb-debug:print-backtrace :count 25 :stream stderr)))
                                 (format stderr "~a~%" c) (finish-output stderr)
                                 (sb-ext:exit :code 1 :abort t)))))
                   (setf code (cond ((null args) (format *error-output* "usage: cl-shanks FILE-OR-DIRECTORY [ARGS...]~%") 2)
                                    ((string= (first args) "--check")
                                     (cond ((and (second args) (find-symbol "PROFILE-RUN" :cl-shanks))
                                            (funcall (find-symbol "PROFILE-RUN" :cl-shanks) (lambda () (if (checked-ok (second args)) 0 1))))
                                           ((second args) (if (checked-ok (second args)) 0 1))
                                           (t (format stderr "usage: cl-shanks --check FILE-OR-DIRECTORY~%") 2)))
                                    ((string= (first args) "--elisp")
                                     ;; For tests: a file of Elisp, then a form.
                                     (load-elisp (second args)) (eval (el-read (make-buf (third args)))) 0)
                                    (t (let ((check t) (path (pop args)))
                                         (when (string= path "--unchecked") (setf check nil path (pop args)))
                                         (cond ((null path) (format stderr "usage: cl-shanks [--check | --unchecked] FILE-OR-DIRECTORY [ARGS...]~%") 2)
                                               ((and check (not (checked-ok path))) 1)
                                               ((find-symbol "PROFILE-RUN" :cl-shanks)
                                                (funcall (find-symbol "PROFILE-RUN" :cl-shanks) (lambda () (run-program path args))))
                                               (t (run-program path args)))))))))))
        (run)))
    (report-times start)
    (finish-output *error-output*)
    (sb-ext:exit :code (logand 255 code) :abort t)))
