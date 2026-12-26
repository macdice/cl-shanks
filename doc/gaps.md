# What the shared files don't say

cl-shanks's checker was written from [pony-semantics](https://github.com/macdice/pony-semantics)
at b23a739.  These are the places where that wasn't enough, and Shanks's Lisp
(or ponyc's source) had to be read.  "Unspecified" in `src/` marks each.

## 1. Corrections, in pony-semantics-corrections.patch

| Where | What |
|---|---|
| `.rules`, `Invoke-Uninferable` | uses `member`, a version 3 word the vocabulary doesn't declare.  The format says a reader rejects that; Shanks's lets it through.  Now `memq`. |
| `.rules`, `Type-Param` | ponyc rejects a capability written on a type parameter unless it is its constraint's (`pass/flatten.c:298`, `:309`).  No rule did (ponyc/00401). |
| `.rules`, `Entity-Form` | a `\c_api\` alias with no type got "only type aliases for a single concrete type..." as well as ponyc's own error (ponyc/00218). |
| `.errors` | "Local variable %s is not assigned a value in all code paths" is the expr pass's (`pass/expr.c:803` calls it), not scope's. |
| `.errors` | "left side must be something that can be assigned to" at `expr/operator.c:583` is `expr_assign`'s, so the expr pass's, not refer's (ponyc/00894). |

## 2. Behaviour that is only in Shanks's Lisp

Best made rules, or declared in the format:

1. **`subcap-generic` and `eqtype` have no rules.**  Both are a few lines over
   judgments that exist (`cap-norm`, `series-results`, `series-starts`,
   `series-result-for`, `subcap-eph`; `subtype` both ways).  `subcap-generic`
   also means something else in `constraint-mode`: a set is met by any member.
2. **Four judgments mean more than their rules.**  Shanks calls each through a
   function: `subtype` gives types with `has-param-p` the benefit of the doubt
   unless `strict-generics`; `method-sub` runs with no `this-cap`;
   `safe-to-move` splits a series into its capabilities; `expr` sets the line
   and whether the value is used, and notes failure (3).  Nothing in the rules
   file says so.
3. **An error stops what is around it.**  Once a part of an expression has
   failed in the expr pass, the expression's own errors are left out, except
   after "can't reference a method without calling it".
4. **`cap-members` of a series is the series**, not the capabilities it may be,
   which Shanks's function of the same name gives.
5. **Γ when a method's check starts**: what is reset, what `this`, `this-cap`,
   `result` and `unset` are, and the scope of a guard's refinements.  A
   judgment `(⊢ᴱ E)` for a definition and one for a program would say this, the
   order of the checks, and what `package` is (Shanks checks one package, so
   never sets it; checking several goes wrong without it).
6. **What is wrong with a specialisation**, `method-group-match`'s argument,
   and how guards are compared for `method-group`.
7. **use commands, C shims and undeclared C names** are Lisp, though
   `.packages` has the tables.

## 3. Passes

`.errors` gives every message's pass and place, and rules give their places, so
which errors ponyc gets as far as reporting follows: those of the earliest
pass.  cl-shanks works this out when it is built, where Shanks and hoof have
lists of message prefixes.  What is missing:

- about 50 of the rules' messages aren't in `.errors` as written, some because
  the text has been filled in ("%s %s cannot specify bareness").  If `expect` named the `.errors` entry, neither
  the text nor the place would have to be matched;
- a lambda's or object literal's body goes through the passes only when
  the expr pass reaches it, so its earlier passes' errors count as expr's;
- "field left undefined in constructor" isn't given after another verify error
  in the method.

## 4. The trees

The rules match `(call F ARGS NAMED)`, `(dot E X TARGS)` and many more, and
`node-part` reads what the parser recorded, but no file says what they are or
how they come from ponyc's tree, whose shape `.grammar` does give.  This was the
largest thing to read from Shanks (about 400 lines here).  The syntax pass's
errors found on the way are what `.syntax` still lacks.  Also unsaid: Γ's `env`
entries are described as lists, but compared as if each were a thing of its own.

## 5. Valid programs the rules reject

ponyc compiles its standard library.  Both checkers, checking its packages'
tests as programs, report:

| Where | Error | Why |
|---|---|---|
| collections, persistent `_test.pony` | "not enough arguments" for `d + ("a", 1)` | an operator's tuple operand is its arguments |
| crypto, buffered, iregex, builtin_test `_test.pony` | "can't reuse name" | not looked into |
| process `_test.pony` | `cannot capture "windows"` | an ifdef's flags inside a lambda aren't names |
| files `_non_root_test.pony` | "array element not a subtype of specified array type" | not looked into |
| net `_test_send.pony` | "match is exhaustive, the else clause is unreachable" | not looked into |

## 6. Conformance cases not as ponyc

With the patch: ponyc/00159 and 00162 (a recursive generic's constraint errors)
and ponyc/00434 ("type parameter constraint has no valid capability", which no
rule gives).  Shanks gets the same three wrong.
