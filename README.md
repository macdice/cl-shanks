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
    ./cl-shanks --trees FILE...       # write the trees the rules match

The type rules are data, in `spec/`, and `src/rules.lisp` compiles them to
Lisp functions when cl-shanks is built.  `src/tree.lisp` makes the trees the
rules match from ponyc's, and `src/host.lisp` has what the rules ask of a
checker: the context, the operations, and the program around them.  Where the
shared files don't say what to do, the code says "Unspecified"; those places
are collected in `doc/gaps.md`, for pony-semantics.

Every package of the program is checked, as ponyc does; the standard library
is only read.  Of the errors found, those of ponyc's earliest pass are
reported, as ponyc stops there.

`./run-tests` runs the shared goals, compares the arithmetic compiled here with
the shared numbers rules, and runs the conformance suite: `tests/not-as-ponyc`
lists the cases that aren't yet as ponyc's own tests want.  After a change that
is meant to change the errors, `./run-tests --remake` keeps the new ones.

## spec/

`spec/` is a copy of [pony-semantics](https://github.com/macdice/pony-semantics),
the description of Pony that hoof, Shanks and Schanks read too, at the commit
`SPEC-COMMIT` names.  It is never edited here: corrections go there.

    tools/update-spec            # copy its newest commit, then make and ./run-tests
    tools/update-spec --check    # is spec/ exactly what SPEC-COMMIT says?
    tools/update-spec --link DIR # work on both at once

The lexer, parser and checker are made from its grammar and rules when
cl-shanks is built.

## Not ported

`--grammar`, the debugger, the editor support (explanations of errors
included), and running programs that use `net` or `remote` (`net` can be
checked against).  Map order is ponyc's, not Shanks's insertion order, so
`./run-tests` ignores the order of tests/collections's lines.  `packages/` is
ponyc 0.78.2's standard library (its licence is there).
