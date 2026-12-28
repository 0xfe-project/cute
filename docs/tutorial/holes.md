---
title: Proving with holes
---

A proof need not be written at once. `?name` leaves a hole:

```cute fragment
open import Cute.Path
open import Cute.Data.Nat

open ℕ

double : ℕ → ℕ
double zero => zero
double (suc n) => suc (suc (double n))

double-is-sum : (n : ℕ) → double n ≡ n + n
double-is-sum zero => refl
double-is-sum (suc n) => ?step
```

`cute check` says what each hole has to be, and what there is to make it
from:

```text
examples/Double.ct:12:25: ?step
  n : ℕ
  : double (suc n) ≡ suc n + suc n
```

A file with holes does not hold, but the rest of it is checked as usual.
A definition with a mistake is still known by its type to those after
it, so a mistake is reported once.

## Trying terms

`cute serve` keeps the file loaded and answers questions about its
holes, one s-expression for each:

```text
(check "examples/Double.ct")
(type 1 "double-is-sum n")
(try 1 "refl")
(try 1 "ap suc ?inner")
(refine 1 "elim n")
```

- `type` answers `(type "double n ≡ n + n")`: the type of a term where
  the hole is.
- `try` with `refl` answers `(wrong "…")`, with the two sides that
  differ.
- `try` with `ap suc ?inner` answers `(fits (hole 2 "inner" …))`: it
  fits, and leaves one hole, which can be tried in turn.
- `refine` says what `<= elim n` would leave to prove: a hole for `zero`
  and one for `suc n1`.

`try` and `refine` do not change the file. An editor can send its text
without saving it: see [Talking to cute](../reference/server.md).
