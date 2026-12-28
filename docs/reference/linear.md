---
title: Linear arithmetic
---

`linear h1 h2 …` proves over the integers that numbers are `≤`, `<`, `≡`
or not equal, and pairs and functions of such facts. It uses the
hypotheses given and then those in scope.

```cute
open import Cute.Path
open import Cute.Data.Int
open import Cute.Data.Integer
open import Cute.Data.Linear

open ℤ

next (x y : ℤ) (below : x < y) : x + 1 ≤ y
next => linear

between : (x y z : ℤ) → x ≤ y → y ≤ z → x ≤ z × x ≤ z + 1
between => linear
```

A checker proven in [`Cute.Data.Linear`](../api/Cute/Data/Linear.md)
rechecks what it finds, so the search is not trusted.

When it finds nothing it says what it had to show and what it used:

```text
neither the hypotheses given nor those in scope settle this by linear arithmetic
  to show
    x < y
  from
    x ≤ y
```

With [`Cute.Data.Division`](../api/Cute/Data/Division.md) imported it
also knows `a / k` and `a % k`, which round down, and `quot a k` and
`rem a k`, which round toward 0, where `k` is a positive numeral.

It rounds, but not completely: some facts that hold only over the
integers are not found. It multiplies only by numerals.

## The same as a tactic

`arithmetic h1 h2 …` from
[`Cute.Tactic.Linear`](../api/Cute/Tactic/Linear.md) proves the same, and
refuses the same. It is a [tactic](tactics.md) written in cute, and takes
longer than `linear`.

```cute
open import Cute.Data.Integer
open import Cute.Tactic.Linear

next-again (x y : ℤ) (below : x < y) : x + 1 ≤ y
next-again => arithmetic
```
