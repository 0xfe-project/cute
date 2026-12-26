---
title: cute
---

cute is a proof assistant for cubical type theory, written in
[heff](https://0xfe-project.github.io/heff/). It checks proofs about
mathematics, and proofs about how functions of C and heff fit together.

- [Tutorial](tutorial/first-proof.md): cute, learned by proving
  something in it
- [Reference](reference/commands.md): the commands, the language, and
  what is trusted
- [API](api/Cute/Path.md): the library, a page for each module

## Examples

In `examples/` of the repository:

- [`Algorithm/Search.ct`](examples/Algorithm/Search.ct): binary search
  as a plain function, proved to find what is there.
- [`Compose.ct`](examples/Compose.ct): calls of C functions, proved to
  fit from their contracts in [`bounds.h`](examples/Contracts/bounds.h).
- [`ComposeHeff.ct`](examples/ComposeHeff.ct): the same with functions
  of heff and C in one proof.
