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
| `(quit)`                | nothing: it ends                                                                      |

In a request, HOLE is the number of a hole. In an answer:

- STANDING is `holds`, `open` (only holes are left), `wrong`, or
  `unread` when FILE or something it imports cannot be loaded.
- HOLE is
  `(hole N "NAME" "FILE" SPAN (given ("x" "TYPE") …) (goal "TYPE"))`.
  `N` is its number until the next `check`. A hole left by `try` counts
  its rows and columns in TERM.
- PROBLEM and NOTE are `(problem "FILE" SPAN "MESSAGE")` and `(note …)`.
- A hole left by `refine` stands where HOLE does, and its NAME is the
  pattern of its clause: `(refine 1 "elim n")` leaves holes named `zero`
  and `suc n1`. What a lemma leaves has a dot before its name:
  `(refine 1 "isProp-sigma")` leaves `.h` and `.k`.
- SPAN is `ROW COLUMN ROW COLUMN`: where the term starts, and where the
  next one could. Both count from 1. When only the row is known, it is
  that whole row.
- A request that cannot be read is answered by `(error "WHY")`.

`try` and `refine` change no file. Whether the whole definition goes
through is for the next `check` to say.

## What is checked again

What was checked is kept until cute ends, by a hash of the module's text
and of all it imports. A module whose hash is the same is not checked
again. A file that exists only as TEXT can be checked, but not imported.

## After a mistake

A definition that does not check is still known by its type to what
comes after it, so one mistake is reported once. A line that cannot be
read costs only the definition it is in; a bracket never closed costs
the file.
