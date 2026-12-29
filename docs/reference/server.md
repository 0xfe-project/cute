---
title: Talking to cute
---

`cute serve` keeps running and answers requests: one s-expression in,
one s-expression out on a line of its own, in the order asked. An
editor, a graphical proof view and a tool that proposes proofs can all
speak it.

A request may run over several lines. In strings `\"`, `\\`, `\n` and
`\t` are escaped.

| Request                 | Answer                                                                                |
| ----------------------- | ------------------------------------------------------------------------------------- |
| `(check "FILE")`        | `(checked "FILE" STANDING HOLE … PROBLEM … NOTE …)`                                   |
| `(check "FILE" "TEXT")` | the same, with TEXT in place of what is on disk, until FILE is checked without a text |
| `(holes)`               | `(holes HOLE …)`                                                                      |
| `(try HOLE "TERM")`     | `(fits HOLE …)`, with the holes TERM leaves, or `(wrong "WHY")`                       |
| `(refine HOLE "RULE")`  | the same for what RULE leaves, one hole for each clause to write under `<= RULE`      |
| `(type HOLE "TERM")`    | `(type "TYPE")` or `(wrong "WHY")`                                                    |
| `(normal HOLE "TERM")`  | `(normal "TERM")` or `(wrong "WHY")`                                                  |
| `(names "FILE" "PART")` | `(names ("NAME" "TYPE") …)`: what FILE sees whose name has PART in it                 |
| `(rests "FILE" "NAME")` | `(rests RELIED …)`: the postulates and contracts that NAME, as FILE sees it, rests on  |
| `(at "FILE" ROW COLUMN)` | `(term SPAN (given KNOWN …) (type "TYPE") (means "NAME"))` or `(wrong "WHY")`            |
| `(quit)`                | nothing: it ends                                                                      |

In a request, HOLE is the number of a hole. In an answer:

- STANDING is `holds`, `open` (only holes are left), `wrong`, or
  `unread` when FILE or something it imports cannot be loaded.
- HOLE is
  `(hole N "NAME" "FILE" SPAN (given ("x" "TYPE") …) (goal "TYPE"))`.
  `N` is its number until the next `check`. A hole left by `try` counts
  its rows and columns in TERM.
- PROBLEM and NOTE are `(problem "FILE" SPAN "MESSAGE")` and `(note …)`.
- RELIED is `(postulate "NAME" "FILE" ROW)` or `(contract "NAME" "FILE" ROW)`.
- A hole left by `refine` stands where HOLE does, and its NAME is the
  pattern of its clause: `(refine 1 "elim n")` leaves holes named `zero`
  and `suc n1`, and `(refine 1 "two-steps n")`, by an eliminator of one's
  own, `(suc (suc n1)) | x`. What a lemma leaves has a dot before its name:
  `(refine 1 "isProp-sigma")` leaves `.h` and `.k`.
- SPAN is `ROW COLUMN ROW COLUMN`: where the term starts, and where the
  next one could. Both count from 1. When only the row is known, it is
  that whole row.
- KNOWN is `("x" "TYPE" (BY SPAN))`: a name in scope, its type, and what
  brought it in, with where that stands.
- A request that cannot be read is answered by `(error "WHY")`.

`try` and `refine` change no file. Whether the whole definition goes
through is for the next `check` to say.

## Any term at a place

`at` answers for the smallest term around a place in FILE, as FILE was last
checked:

- SPAN is where the term stands, and `type` what it is of. A term that is
  wrong has the type that is wanted of it. `type` is left out when none is
  known.
- `means` stands there when the term is a name of something defined. It is the
  full name, and that of a constructor begins with its type:
  `Cute.Data.Nat.ℕ.suc`. So it tells which one is meant when two types have a
  constructor of one name.
- BY is `parameter`, `clause` for what the patterns of a clause name,
  `equation` for the name after `in`, `lambda`, `let`, `where`, `type` for a
  name in `(x : A) → B` or `(x : A) × B`, `dimension`, or `field` for a field
  above in a record. SPAN is that of the whole clause or `λ`, not of the name.
  A name that nothing in the text brings in, as a field that `include` takes
  in, has no BY.
- Patterns, keywords and what stands under `#refuse` are no terms. The answer
  is then `wrong`, and so it is for a term that is never checked, because of a
  mistake before it or in a case that cannot be.

Only the definition around the place is checked again for this, so an answer
takes as long as that definition.

## What is checked again

What was checked is kept until cute ends. A module is not checked again
while its text and all it imports are the same.

When a module has changed, a definition in it is not checked again
while these are the same:

- its own text, apart from remarks, line breaks and where it stands
- what each name in it means
- each definition it names, and each of those that one names, and so on:
  their bodies as well as their types
- what is accelerated before it
- the version of cute

A definition that leaves a hole, a problem or a note is always checked
again. So are `#normal` and the other commands. A definition that uses
a string is checked again when anything in `Cute.Data` has changed, and
one that uses a tactic, such as `linear`, when anything before it has,
because a tactic can use what the definition does not name.

The answers are those of a cute just started. Nothing is kept on disk,
and `cute check` starts from nothing each time.

A file that exists only as TEXT can be checked, but not imported.

## After a mistake

A definition that does not check is still known by its type to what
comes after it, so one mistake is reported once. A line that cannot be
read costs only the definition it is in, also where a bracket is never
closed. While FILE is `unread`, its holes and names stay those of when
it last could be read.
