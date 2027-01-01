---
title: Contracts of C and heff
---

A contract states what a function written in C or heff requires and what it
guarantees. You write it as a comment in the source file of the function.
When you import that file, cute reads the contracts but not the function
bodies.

## C

`import Contracts.Bounds` looks for `Contracts/bounds.h`, and then for
`Contracts/bounds.c`. For a module name of several words, such as
`BinarySearch`, the file is `binary_search.h`. Each function with a contract
in [ACSL](https://frama-c.com/html/acsl.html) becomes a [`Contract`](../api/Builtin/Contract.md) with the name of the
function.

- **Clauses:** cute reads `requires`, `assigns` and `ensures`. They can use
  `\result`, `\old`, `\at(…, Pre)`, `\valid`, `\valid_read`, `\separated`,
  `\let`, and `\forall` and `\exists` over `integer`. `decreases` is ignored,
  so the contract does not say that the function terminates.
- **Errors:** A contract must have an `assigns` clause. If it does not, or if
  it uses anything else that cute does not support, cute reports an error
  with the line.
- **Types:** The supported types are the 32-bit and 64-bit types of
  `<stdint.h>`, `int` with 32 bits, and `size_t` with 64 bits. [Frama-C](https://frama-c.com/) uses
  the same sizes.
- **Preprocessor:** Included files are not read. Macros and conditionals are
  errors, except for an include guard.
- **Memory:** Memory is a collection of blocks, each containing numbers of
  one type. Two pointers can point into the same block. `\separated` states
  that they do not overlap.
- **Division:** `/` and `%` round toward 0, as in C. In cute they become
  `quot` and `rem`.
- **Results:** The result of a `void` function is `⋆`.

## heff

In heff, a contract is a comment `{-@ … -}` above the type of the function.
It uses the same clauses:

```haskell
{-@ requires 0 < \length(xs);
    ensures \forall integer i; 0 <= i < \length(xs) ==> \result.1 <= xs[i] <= \result.2;
-}
extremes : (xs : Array Int32) -> (Int32, Int32)
```

- **Files:** `import Contracts.Ranges` looks for `Contracts/ranges.hf`. It is
  an error if a header or a C file with the same name exists next to it.
- **Arrays:** An array is a value, and functions do not modify memory. There
  is therefore no `assigns`, `\old` or `\valid`. `\length(xs)` is the length
  of an array.
- **Results:** If a function returns several results, `\result.1` is the
  first one.
- **Division:** `/` and `%` round down, like `/` and `%` in cute.
- **Types:** The supported types are `Int32`, `Int64`, `UInt32`, `UInt64`,
  `Int`, and `Array` of these.
- **Argument names:** cute takes the names of the arguments from the type. If
  the type does not name them, it takes them from the clause below the type.

## Fitting calls together

Given the contracts of some functions, you can prove that calling them in a
certain order satisfies another contract. You describe the calls in cute with
`call f arguments (λ result → …)` and `give result`. `Fits contract body`
states two things: each call satisfies the `requires` of the function it
calls, and the `ensures` of all calls together imply the `ensures` of
`contract`.

The theorem `fits-is-honest` shows why this is useful: if every function that
is called satisfies its contract, then the calls together satisfy `contract`.

[`linear`](https://0xfe-project.github.io/cute-std/reference/reasoning/#linear-arithmetic) can prove the arithmetic parts of
`Fits`. You pass it the parts of `requires` and `ensures` that it needs. For
longer proofs, see `level-fits` in
[`examples/Compose.ct`](examples/Compose.ct), which writes to memory, and
[`examples/ComposeHeff.ct`](examples/ComposeHeff.ct), which calls functions
from both languages.

## What is believed

cute does not verify two things: that each function body satisfies its
contract, and that the real code makes the calls you described. `cute check`
lists the contracts that each file depends on.
