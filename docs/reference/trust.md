---
title: What is trusted
---

| Part                                 | If it is wrong                                                         |
| ------------------------------------ | ---------------------------------------------------------------------- |
| `src/cute/kernel/`                   | a false proof may be accepted                                          |
| `src/cute/emit/`                     | the program written may not be the one proven                          |
| `src/cute/contract/`                 | the contract proven about may not be the one the C or heff file states |
| `src/cute/elab/`, `src/cute/syntax/` | something right is refused, or an error is hard to read                |

The kernel rechecks every declaration the elaborator makes from the
start.

## The kernel

It has no formal proof of soundness. What stands in for one:

- independent audits;
- random terms and their mutants, in `test/fuzz.hf`;
- substitution commuting with evaluation, in `test/coherence.hf`;
- Cubical Agda rechecking all of `lib` in CI. `examples` are not
  rechecked there.

The holes audits found had one cause: a shortcut that holds only under a
condition that was not checked in full. A new shortcut in the kernel
needs its condition written down, and a case where the condition fails
in `test/Programs/Refusals.ct` or `test/soundness.hf`.

## What is written out

The writers of heff and C are not proven either. CBMC and Frama-C check
the contracts of the C, the heff checks its own as it runs, and the C is
tested under ASan and UBSan.
