;;;; dump.lisp --- cl-shanks --trees: a program's trees, written as
;;;; spec/tree-format-1.md says, for pony-semantics's tools/check-trees.

(in-package :cl-shanks.check)

(defun write-tree (x o)
  (flet ((record (kind parts)
           (format o "(~a" kind)
           (loop for (name value . listp) in parts
                 do (format o " (~a" name)
                    (if listp (dolist (v value) (write-char #\Space o) (write-tree v o)) (progn (write-char #\Space o) (write-tree value o)))
                    (write-char #\) o))
           (write-char #\) o)))
    (etypecase x
      (null (write-string "nil" o))
      ((eql t) (write-string "t" o))
      (symbol (let ((s (symbol-name x))) (format o (if (or (find #\' s) (member s '("nil" "t") :test #'string=)) "|~a|" "~a") s)))
      (integer (format o "~d" x))
      (double-float (if (or (/= x x) (> (abs x) most-positive-double-float)) (write-string "1e999" o)
                        (let ((*read-default-float-format* 'double-float)) (prin1 x o))))
      (string (write-char #\" o)
       ;; Of a program's string each character is a byte; of a name's or a
       ;; file's it may be more.
       (loop for b across (if (every (lambda (c) (< (char-code c) 256)) x) (map 'vector #'char-code x) (sb-ext:string-to-octets x :external-format :utf-8))
             do (case b (10 (write-string "\\n" o)) (9 (write-string "\\t" o)) ((34 92) (write-char #\\ o) (write-char (code-char b) o))
                  (t (if (<= 32 b 126) (write-char (code-char b) o) (format o "\\x~(~2,'0x~)" b)))))
       (write-char #\" o))
      (ent (record "entity" `(("kind" ,(ent-kind x)) ("name" ,(ent-name x)) ("tparams" ,(ent-tparams x) . t) ("provides" ,(ent-provides x) . t)
                              ("fields" ,(ent-fields x) . t) ("methods" ,(ent-methods x) . t) ("alias" ,(ent-alias x)) ("cap" ,(ent-cap x))
                              ("annotations" ,(ent-annotations x) . t))))
      (meth (record "method" `(("kind" ,(meth-kind x)) ("name" ,(meth-name x)) ("cap" ,(meth-cap x)) ("bare" ,(and (meth-bare x) t))
                               ("tparams" ,(meth-tparams x) . t) ("params" ,(meth-params x) . t) ("ret" ,(meth-ret x)) ("partial" ,(meth-partial x))
                               ("guard" ,(meth-guard x)) ("body" ,(meth-body x)) ("annotations" ,(meth-annotations x) . t))))
      (module (record "module" `(("uses" ,(module-uses x) . t) ("ffi" ,(module-ffi x) . t) ("entities" ,(module-entities x) . t))))
      (cons (write-char #\( o)
       (loop (write-tree (pop x) o)
             (cond ((null x) (return)) ((consp x) (write-char #\Space o)) (t (write-string " . " o) (write-tree x o) (return))))
       (write-char #\) o)))))

(defun dump-trees (files o)
  "Write to the stream O the trees of each of FILES that has no syntax error."
  (dolist (f files)
    (multiple-value-bind (m errors) (parse-module (read-octets f) f "$main")
      (unless errors (write-string "(file " o) (write-tree f o) (write-char #\Newline o) (write-tree m o) (write-line ")" o)))))
