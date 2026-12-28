---
title: What is trusted
---

| Part                                 | If it is wrong                                                         |
| ------------------------------------ | ---------------------------------------------------------------------- |
| `src/cute/kernel/`                   | a false proof may be accepted                                          |
| `Cute.Program.C`                     | the program written may not be the one proven                          |
| `src/cute/contract/`                 | the contract proven about may not be the one the C or heff file states |
| `src/cute/elab/`, `src/cute/syntax/` | something right is refused, or an error is hard to read                |

The kernel rechecks every declaration the elaborator makes from the
start.

## The kernel

It has no formal proof of soundness. What stands in for one:

- independent audits;
- random terms and their mutants, in `test/fuzz.hf`;
- substitution commuting with evaluation, in `test/coherence.hf`.

The holes audits found had one cause: a shortcut that holds only under a
condition that was not checked in full. A new shortcut in the kernel
needs its condition written down, and a case where the condition fails
in `test/Programs/Refusals.ct` or `test/soundness.hf`.

Two terms that begin with the same definition are equal when what it is
applied to is equal, so the kernel compares that before it unfolds the
definition. The other way does not hold: when it fails, both are
unfolded and compared in full. It is tried four times at most on the way
into a term, so that unequal terms are not compared again and again. The
cases are in `test/Programs/Comparing.ct`.

## Postulates

`cute check` ends by saying which postulates the definitions of each file
it is given rest on, those of imported files too:

```text
test/Programs/Trusting.ct rests on these postulates:
  odd-fact, test/Programs/Trusting/Given.ct:4
  Deep.fact, test/Programs/Trusting/Given.ct:8
  Thing, test/Programs/Trusting.ct:5
```

A postulate that nothing uses is not listed. The contracts that are taken
on trust are listed [in the same way](contracts.md#what-is-believed). The
library has no postulates. For one definition, ask
[`(rests "FILE" "NAME")`](server.md) of `cute serve`.

## What is written out

`Cute.Program.C` is a cute function, yet nothing is proven of the C it
gives: cute has no semantics of C. Frama-C proves the contracts of that
C again, and it is tested under ASan and UBSan.
