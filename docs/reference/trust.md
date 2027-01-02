---
title: What is trusted
---

A proof is only as reliable as the code that checks it. This table shows
what a bug in each part of cute can cause:

| Part                                 | Possible effect of a bug                                                             |
| ------------------------------------ | ------------------------------------------------------------------------------------ |
| `src/cute/kernel/`                   | cute accepts a wrong proof                                                           |
| `Cute.Program.C`                     | the generated C program differs from the one that was proven correct                 |
| `src/cute/contract/`                 | the contract that was proven differs from the one in the C or heff file              |
| `src/cute/elab/`, `src/cute/syntax/` | cute rejects a correct proof, or gives a confusing error message                     |

The elaborator does not have to be trusted, because the kernel checks every
declaration it produces again from scratch.

## The kernel

The kernel has not been formally proven sound. Instead, it is checked in
these ways:

- independent audits;
- tests with random terms and mutations of them, in `test/fuzz.hf`;
- tests that substitution commutes with evaluation, in `test/coherence.hf`.

All the soundness bugs that the audits found had the same cause: a shortcut
that is valid only under some condition, which the kernel did not check
completely. When you add a shortcut to the kernel, write down its
condition, and add a test in which the condition fails to
`test/Programs/Refusals.ct` or `test/soundness.hf`.

One such shortcut is used to compare two applications of the same
definition. If the arguments are equal, so are the applications, and the
kernel does not have to unfold the definition. If the arguments differ, the
applications can still be equal, so the kernel unfolds both and compares
the results. It tries this shortcut at most four times on the way into a
term, to avoid comparing unequal terms over and over. The tests are in
`test/Programs/Comparing.ct`.

## Postulates

At the end of its output, `cute check` lists the postulates that each given
file depends on, including postulates from imported files:

```text
test/Programs/Trusting.ct rests on these postulates:
  odd-fact, test/Programs/Trusting/Given.ct:4
  Deep.fact, test/Programs/Trusting/Given.ct:8
  Thing, test/Programs/Trusting.ct:5
```

Postulates that are not used are not listed. Contracts that are assumed
without a proof are listed [in the same way](contracts.md#what-is-believed).
The library does not contain any postulates. To see what a single
definition depends on, send [`(rests "FILE" "NAME")`](server.md) to
`cute serve`.

## Generated C

`Cute.Program.C` is a cute function that generates C code. Nothing is
proven about the generated code itself, because cute does not have a
semantics of C. To make up for this, [Frama-C](https://frama-c.com/) proves the contracts of the
generated code again, and the code is tested with ASan and UBSan.
