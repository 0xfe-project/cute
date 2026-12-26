---
title: Verified programs
---

`lib/Cute/Verify/` holds a small imperative
[language](../api/Cute/Verify/Language.md), its
[semantics](../api/Cute/Verify/Semantics.md), its weakest preconditions,
and the [proofs](../api/Cute/Verify/Soundness.md) that a `Verified`
program does not fault, meets its contract and ends. Such a program can
be written out as heff or C.

- A contract must mean something: each array read in range, each divisor
  not zero. `Meaningful` asks for it.
- A caller sees only the contract of what it calls. `lent a` leaves an
  array as it is; `given a` may write to it. Arrays passed together must
  differ.
- `Recursive` programs give a variant that falls at each call. Running
  out of C stack is not covered.

## From a function

`program NAME runs FUNCTION` makes such a program out of an ordinary
function, with a proof that both compute the same. From
[`examples/Fill.ct`](https://github.com/0xfe-project/cute/blob/main/examples/Fill.ct):

```cute fragment
fill-from (what count : ℤ) : ℕ → ℤ → Array → ℤ × Array
fill-from zero at cells = (at , cells)
fill-from (suc n) at cells =
  if at <? count
  then fill-from what count n (at + 1) (written cells at what)
  else (at , cells)

program filling runs fill-from
  what : int64
  count : uint64
  cells : int64 array
  at : uint64 from 0
  returns filled : uint64
  requires count ≡ Size cells
  ensures (k : ℤ) → 0 ≤ k → k < Size cells → read cells k ≡ what
  invariant 0 ≤ at × at ≤ Size cells × ((k : ℤ) → 0 ≤ k → k < at → read cells k ≡ what)
  decreases count - at
```

- The function counts down a natural number, tests one condition, and
  calls itself until the condition fails. It may choose between several
  such calls, but not return from the middle.
- An array changes in place: `written cells i n` becomes a store. The
  old value cannot be read afterwards.
- `x : T from e` is a variable that starts at `e`. The others are
  arguments.
- The statement defines, in the namespace `filling`, the program `code`,
  the function `compute` it is to agree with, and the proof `agrees`.
  The translation is not trusted: were it wrong, `agrees` would not
  check.
- That `code` meets its contract is still to be proven, as a `Verified`.

## Writing them out

A `.ct` file says what to write, and `cute check FILE` writes it once
the file holds. Files that are only imported write nothing.

```cute fragment
trust Cute.Verify.Soundness

emit lowest-remainder
  heff with full contracts to "heff"
  c with cbmc contracts up to 6 to "c/cbmc"
  c with acsl contracts to "c/acsl"
```

- heff takes `full`, `boundary` or `without contracts`; C takes `acsl`,
  `cbmc … up to N` or `without contracts`. `N` is the longest array CBMC
  tries.
- `without contracts` leaves the preconditions out of the output: the
  caller has to read them in the source.
- All a program calls must be emitted by the same file to the same
  directory, and a directory belongs to one file: a later one overwrites
  it.
- `emit unproven f` is the only way to write a program that is not
  proven. The first line of each file says which it is, and names the
  postulates used.
- A program whose contract speaks of the old elements of an array cannot
  be called by one emitted for CBMC.

[`test/Emission/`](https://github.com/0xfe-project/cute/tree/main/test/Emission)
has programs that are written out and tested.
