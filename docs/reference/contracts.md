---
title: Contracts of C and heff
---

A contract is a comment in the source file. cute reads it, and never the
body.

## C

`import Contracts.Bounds` finds `Contracts/bounds.h`, or
`Contracts/bounds.c` if there is no such header, as `BinarySearch` finds
`binary_search.h`. Each function with a contract in ACSL becomes a
[`Contract`](../api/Cute/Contract.md) of its own name.

- Read: `requires`, `assigns` and `ensures`, with `\result`, `\old`,
  `\at(…, Pre)`, `\valid`, `\valid_read`, `\separated`, `\forall`,
  `\exists` and `\let` over `integer`. `decreases` is passed over:
  nothing is claimed of ending.
- A contract without `assigns` is refused, and so is anything else, with
  its line.
- The types are those of `<stdint.h>` of 32 and 64 bits, `int` as 32
  bits and `size_t` as 64, as Frama-C takes them. Included files are not
  read, and macros and conditions are refused but for an include guard.
- Memory is blocks of numbers of one type each. Pointers may point into
  the same block; `\separated` says that they do not overlap.
- `/` and `%` round toward 0, as in C, and are read as `quot` and `rem`.
- A function that returns nothing gives `⋆`.

## heff

In heff the comment is `{-@ … -}`, with the same clauses, above the type
of the function:

```haskell
{-@ requires 0 < \length(xs);
    ensures \forall integer i; 0 <= i < \length(xs) ==> \result.1 <= xs[i] <= \result.2;
-}
extremes : (xs : Array Int32) -> (Int32, Int32)
```

- `import Contracts.Ranges` finds `Contracts/ranges.hf`. A header or a C
  file of the same name beside it is an error.
- Arrays are values and nothing is written to: there is no `assigns`,
  `\old` or `\valid`, and `\length(xs)` is how long an array is. Of
  several results, `\result.1` is the first.
- `/` and `%` round down, as cute's own do.
- Read: functions of `Int32`, `Int64`, `UInt32`, `UInt64`, `Int`, and
  `Array` of these. The arguments are named in the type, or else by the
  clause below it.

## Fitting calls together

How functions fit is said in cute, as the calls a body makes:
`call f arguments (λ result → …)` and `give result`.
`Fits contract body` asks that each call meets the `requires` of what it
calls, and that the `ensures` of the calls give that of the whole.

`fits-is-honest` proves what this is worth: if what is called keeps its
contract, so do these calls.

[`linear`](reasoning.md#linear-arithmetic) proves what is about numbers in it, from the parts
of `requires` and `ensures` that it is given. For a longer proof see
`level-fits` in
[`examples/Compose.ct`](examples/Compose.ct), which writes to memory,
and [`examples/ComposeHeff.ct`](examples/ComposeHeff.ct), which calls
functions of both languages.

## What is believed

That each body meets its contract, and that the body of the whole makes
these calls. `cute check` lists the contracts a file rests on.
