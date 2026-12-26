;; Enough of ERT to run Shanks's tests.
(defvar ert-pass 0) (defvar ert-fail 0)
(defmacro should (x) `(let ((v ,x)) (unless v (error "should: %S" ',x)) v))
(defmacro should-not (x) `(when ,x (error "should-not: %S" ',x)))
(defmacro should-error (x &rest r)
  `(let ((e (condition-case err (progn ,x nil) (error err)))) (unless e (error "no error: %S" ',x)) e))
(defmacro ert-deftest (name args &rest body)
  `(condition-case err (progn ,@body (setq ert-pass (1+ ert-pass)))
     (error (setq ert-fail (1+ ert-fail)) (message "FAIL %s: %S" ',name err))))
