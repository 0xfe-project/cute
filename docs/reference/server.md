---
title: Server for editors
---

`cute serve` keeps running and answers requests. It reads one
s-expression at a time and prints one s-expression on a single line as
the answer, in the order of the requests. Editors, graphical proof
viewers and tools that suggest proofs can all use it.

A request can span several lines. In strings, `\"`, `\\`, `\n` and `\t`
are escapes.

| Request                 | Answer                                                                                |
| ----------------------- | ------------------------------------------------------------------------------------- |
| `(check "FILE")`        | `(checked "FILE" STANDING HOLE … PROBLEM … NOTE …)`                                   |
| `(check "FILE" "TEXT")` | the same, but with TEXT instead of the file on disk, until FILE is checked without a text |
| `(holes)`               | `(holes HOLE …)`                                                                      |
| `(try HOLE "TERM")`     | `(fits HOLE …)` with the holes that TERM leaves, or `(wrong "WHY")`                   |
| `(refine HOLE "RULE")`  | the same for RULE, with one hole for each clause to write below `<= RULE`             |
| `(type HOLE "TERM")`    | `(type "TYPE")` or `(wrong "WHY")`                                                    |
| `(normal HOLE "TERM")`  | `(normal "TERM")` or `(wrong "WHY")`                                                  |
| `(names "FILE" "PART")` | `(names ("NAME" "TYPE") …)`: the names in scope in FILE that contain PART             |
| `(rests "FILE" "NAME")` | `(rests RELIED …)`: the postulates and contracts that NAME depends on, where NAME is a name in scope in FILE |
| `(at "FILE" ROW COLUMN)` | `(term SPAN (given KNOWN …) (type "TYPE") (means "NAME"))` or `(wrong "WHY")`            |
| `(quit)`                | no answer: cute exits                                                                 |

In a request, HOLE is the number of a hole. In an answer:

- STANDING is `holds`, `open` (there are holes but no errors), `wrong`,
  or `unread` if FILE or something it imports cannot be loaded.
- HOLE is
  `(hole N "NAME" "FILE" SPAN (in "MODULE" "DEFINITION") (given ("x" "TYPE") …) (goal "TYPE"))`.
  If the value of the hole follows from the rest of the definition,
  `(found "TERM")` comes after the goal. The hole stays open until you write a
  term there. `N` is the number of the hole until the next `check`. For a hole left
  by `try`, the rows and columns are positions in TERM.
- PROBLEM is
  `(problem "FILE" SPAN "MESSAGE" (in "MODULE" "DEFINITION") (code "C0301") (help "…"))`. The code
  is explained on the page [Errors](errors.md), and the help is advice on
  how to fix the problem.
- NOTE is `(note …)` with the same contents. It only has a code if it
  reports a statement that `#refuse` refused.
- `(in "MODULE" "DEFINITION")` names the module and the definition that
  the hole, problem or note is in, as in `(in "Algebra.Group" "Sub.inverse")`
  for `inverse` in `namespace Sub`. DEFINITION is left out outside of a
  definition, such as in an `import` or a `#normal`. The whole form is left out
  if FILE is `unread`.
- `(wrong "WHY")` can also have a code and help:
  `(wrong "WHY" (code "…") (help "…"))`. In all three forms, `(code …)`
  and `(help …)` are left out if there is no code or no help.
- RELIED is `(postulate "NAME" "FILE" ROW)` or `(contract "NAME" "FILE" ROW)`.
- A hole left by `refine` has the same position as HOLE, and its NAME is
  the pattern of its clause. `(refine 1 "elim n")` leaves holes named
  `zero` and `suc n1`. With an eliminator that you defined yourself,
  `(refine 1 "two-steps n")` leaves a hole named `(suc (suc n1)) | x`. If
  the rule is a lemma, the names start with a dot:
  `(refine 1 "isProp-sigma")` leaves `.h` and `.k`.
- SPAN is `ROW COLUMN ROW COLUMN`: the position where the term starts,
  and the position directly after its end. Rows and columns start at 1.
  If only the row is known, the span covers the whole row.
- KNOWN is `("x" "TYPE" (BY SPAN))`: a name in scope, its type, how it
  was introduced, and where.
- If a request cannot be parsed, the answer is `(error "WHY")`.

`try` and `refine` do not change any files. They also do not check the
whole definition. The next `check` does that.

## Any term at a place

`at` describes the smallest term around a position in FILE, using the
text of FILE from the last check:

- SPAN is the position of the term, and `type` is its type. If the term
  has an error, `type` is the expected type. If no type is known, `type`
  is left out.
- `means` is only there if the term is the name of a definition. It gives
  the full name. For a constructor, the full name includes its type, as
  in `Builtin.Nat.ℕ.suc`, so you can tell apart constructors of
  different types that have the same name.
- BY is one of `parameter`, `clause` for a name from the patterns of a
  clause, `equation` for the name after `in`, `lambda`, `let`, `where`,
  `type` for a name in `(x : A) → B` or `(x : A) × B`, `dimension`, or
  `field` for an earlier field of a record. SPAN is the position of the
  whole clause or `λ`, not of the name. If the name does not appear in
  the text, like a field that comes from `include`, there is no BY.
- Patterns, keywords and everything below `#refuse` are not terms, so the
  answer is `wrong`. The answer is also `wrong` for a term that was never
  checked, because of an earlier error or because its case is impossible.

To answer, cute checks the definition around the position again, but
nothing else. The answer takes as long as checking that definition.

## What is checked again

cute keeps the results of a check until it exits. A module is not
checked again if its text and everything it imports are unchanged.

If a module has changed, a definition in it is not checked again as long
as all of these are unchanged:

- its own text, apart from comments, line breaks and its position
- the meaning of each name in it
- the types and bodies of all the definitions it uses, directly or
  indirectly
- the `accelerate` statements before it
- the version of cute

A definition with a hole, a problem or a note is always checked again.
The same is true for `#normal` and the other commands. A definition that
uses a string is checked again if anything in `Builtin` has changed.

The answers are the same as if cute had just been started. Nothing is
saved to disk, so `cute check` always checks everything.

You can check a file that only exists as TEXT, but you cannot import it.

## After a mistake

If a definition has an error, later definitions can still use it with
its declared type, so each error is reported only once. A syntax error
only affects the definition it is in, even if a bracket is never closed.
While FILE is `unread`, cute keeps the holes and names from the last time
it could be loaded.
