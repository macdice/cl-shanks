# cl-shanks

A port of [Shanks](https://github.com/macdice/shanks), the Pony interpreter,
to SBCL.  Each method is compiled to native code by SBCL the first time it is
called, for the types it is called with.

    make SBCL=/path/to/sbcl      # or let ./cl-shanks build itself
    ./cl-shanks examples/hello.pony
    ./run-tests

To bootstrap hoof:

    export HOOF_BUILTIN=$PWD/lib/builtin CL_SHANKS_HASH=fnv
    HOOF_BOOT="/path/to/cl-shanks/cl-shanks src" ./build.sh

`CL_SHANKS_HASH=fnv` hashes strings as hoof's runtime does.  hoof's output
order depends on it for now; the default is ponyc's SipHash.  `CL_SHANKS_TIMES=1`
reports times, `CL_SHANKS_NURSERY=MB` sets the allocation between collections.

## Checking

Programs are checked before they run, and one with errors doesn't run:

    ./cl-shanks PROGRAM [ARGS...]     # check, then run
    ./cl-shanks --check PROGRAM       # only check
    ./cl-shanks --unchecked PROGRAM   # only run

The checker is Shanks's own source, unmodified, in `elisp/`: SBCL compiles it,
and the shared rules it includes (`spec/pony-0.78.2/pony-0.78.2.rules`),
through a small Emacs Lisp layer, `src/elisp.lisp`.  To update it, copy
shanks-{match,grammar,parser,rules,check}.el from Shanks and run `make`.

`./run-tests` runs the conformance suite and compares every error with what
Shanks gives in Emacs (`tests/check.expected`).

One difference: Shanks checks a program's main package only.  Here each of the
program's own packages is checked, as ponyc does; the standard library isn't.

## spec/

`spec/` is a copy of [pony-semantics](https://github.com/macdice/pony-semantics),
the description of Pony that hoof, Shanks and Schanks read too, at the commit
`SPEC-COMMIT` names.  It is never edited here: corrections go there.

    tools/update-spec            # copy its newest commit, then make and ./run-tests
    tools/update-spec --check    # is spec/ exactly what SPEC-COMMIT says?
    tools/update-spec --link DIR # work on both at once

The lexer, parser and checker are made from its grammar and rules when
cl-shanks is built.  `./run-tests` also compares the arithmetic compiled here
with the rules of its `.numbers` file.

As the checker is Shanks's, agreeing with Shanks says nothing about whether the
rules are right, only that this Emacs Lisp layer works.

## Not ported

`--grammar`, the debugger, the editor support (explanations of errors
included), and running programs that use `net` or `remote` (`net` can be
checked against).  Map order is ponyc's, not Shanks's insertion order, so
`./run-tests` ignores the order of tests/collections's lines.  `packages/` is ponyc 0.78.2's
standard library (its licence is there).
