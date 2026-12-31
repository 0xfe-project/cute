---
title: Documentation
---

cute is a proof assistant for cubical type theory, written in
[heff](https://0xfe-project.github.io/heff/). You can use it to prove
theorems in mathematics, and to prove that functions written in C or heff
work together correctly.

- The [tutorial](tutorial/first-proof.md) introduces cute by proving a small
  theorem.
- The [reference](reference/commands.md) describes the commands, the
  language, and what you have to trust.
- The API has a page for [what is part of the language](api/Primitives.md) and
  for each module of `Builtin`, such as [`Builtin.Path`](api/Builtin/Path.md).
- The [standard library](https://0xfe-project.github.io/cute-std/) has its own
  site.

## Examples

These are in the `examples/` directory of the repository:

- [`Algorithm/Search.ct`](examples/Algorithm/Search.ct): binary search as an
  ordinary function, with a proof that it finds the key if the array
  contains it.
- [`Compose.ct`](examples/Compose.ct): calls of C functions, with a proof
  that they are correct, based on the contracts in
  [`bounds.h`](examples/Contracts/bounds.h).
- [`ComposeHeff.ct`](examples/ComposeHeff.ct): the same for a mixture of
  heff and C functions.
