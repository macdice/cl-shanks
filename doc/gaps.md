# What the shared files don't say

cl-shanks's checker was written from [pony-semantics](https://github.com/macdice/pony-semantics)
at b23a739, and it now uses ab90cd7.  These are the places where that wasn't enough, and Shanks's Lisp
(or ponyc's source) had to be read.  "Unspecified" in `src/` marks each.

## 1. Corrections, made there in 80c6143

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

Each `expect` of the rules now names its message in `.errors`, by `(source
error ...)`, and `.errors` gives its pass; so which errors ponyc gets as far as
reporting follows without looking at any text: those of the earliest pass.
What is still only in the code here:

- a lambda's or object literal's body goes through the passes only when
  the expr pass reaches it, so its earlier passes' errors count as expr's;
- "field left undefined in constructor" isn't given after another verify error
  in the method;
- the passes of the messages that ponyc hasn't (below), and of the host's own.

## 4. The trees

The trees the rules match weren't described, and were the largest thing to read
from Shanks.  `tree-format-1.md` and `.trees`, written from this, now say:
`cl-shanks --trees FILE...` writes a program's trees for pony-semantics's
`tools/check-trees`.  For 2,346 files they are the same as Shanks's, but that
Shanks reads the Pony names `t` and `nil` as true and false.

What is left: the syntax pass's errors found while making them are what
`.syntax` still lacks, and Γ's `env` entries are described as lists, but
compared as if each were a thing of its own.

## 5. Where the rules and ponyc disagree

ponyc 0.78.2's own front end (`tools/ponyc-front/build` in pony-semantics) was
asked about small programs for the messages it doesn't have.  Shanks and
cl-shanks say the same of all of them, so these are the rules'.

The rules reject what ponyc accepts:

| Program | The rules say |
|---|---|
| `(consume a.b).x = 1` | consuming a field is only allowed if it is reassigned... |
| `s = f(consume s, if b then return else 1 end)`, `s` a field | this return leaves the assignment to 's' while 's' is consumed |
| a `\noalloc\` method that calls a behaviour | a 'noalloc' method cannot call a behaviour... |
| an interface that provides a trait with a `\noalloc\` method | interface I inherits the 'noalloc' method... |
| `class C[A = C]`, `class C[A, B = C[A]]` | default type argument for 'A' depends on itself |
| a trait's method body with a local named as a field of the class that provides the trait | can't reuse name (ponyc: only for a method's name) |
| `(let _ = U8(1)) + 1` | can't read from '_' |

ponyc rejects what the rules accept:

| Program | ponyc says |
|---|---|
| a trait with methods `foo` and `fOO` | can't reuse name 'fOO' |
| a class that provides two traits, one with `foo` and one with `fOO` | provided method 'fOO' differs only in case from 'foo' |
| `try return else None then ... end` | try expression never results in an error |

Both reject, but not alike: a call of a `ref` method on `this` before all the
fields are set (ponyc: "receiver type is not a subtype of target type"); a
struct in a union, `if c then S else None end` ("right side must be a subtype of
left side"); a local consumed in a `then` clause that a `break` leaves by
("identifier 's' is consumed when the loop exits"); `iftype (A, A) <: ...`
("can't reuse name 'A'").

ponyc fails an assertion (as built there, with assertions on) for `1.>add(1)`,
for a local called `tHIS`, and for a field and a method of one name; the rules
accept the last.  Of the annotations, the rules know a `nomutate` that isn't in
0.78.2.

Not asked: "Cannot reassign parent object of a consumed field...", "the compiler
can't yet match a whole tuple...", and the three from later ponycs.

## 6. Valid programs the rules reject

ponyc compiles its standard library.  Both checkers, checking its packages'
tests as programs, report:

| Where | Error | Why |
|---|---|---|
| collections, persistent `_test.pony` | "not enough arguments" for `d + ("a", 1)` | an operator's tuple operand is its arguments |
| crypto, buffered, iregex, builtin_test `_test.pony` | "can't reuse name" | not looked into |
| process `_test.pony` | `cannot capture "windows"` | an ifdef's flags inside a lambda aren't names |
| files `_non_root_test.pony` | "array element not a subtype of specified array type" | not looked into |
| net `_test_send.pony` | "match is exhaustive, the else clause is unreachable" | not looked into |

## 7. Conformance cases not as ponyc

ponyc/00159 and 00162 (a recursive generic's constraint errors)
and ponyc/00434 ("type parameter constraint has no valid capability", which no
rule gives).  Shanks gets the same three wrong.
