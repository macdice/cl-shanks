SBCL ?= sbcl
HEAP ?= 6000
SPEC = spec/pony-0.78.2/pony-0.78.2

build/cl-shanks: $(wildcard src/*.lisp) $(shell find packages -type f) $(SPEC).grammar $(SPEC).rules $(SPEC).errors
	$(SBCL) --dynamic-space-size $(HEAP) --control-stack-size 500 --noinform --no-userinit --no-sysinit --non-interactive --load src/build.lisp

test: build/cl-shanks
	./run-tests

clean:
	rm -rf build

.PHONY: test clean
