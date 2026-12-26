---
title: A first proof
---

## Installing

With heff 0.8.3:

```sh
git clone https://github.com/0xfe-project/cute
cd cute
heff build
```

This makes `.heff/bin/cute`. The commands below are run in the directory
`cute`, so that the library in `lib/` is found.

## A function

Write `examples/Double.ct`:

```cute
open import Cute.Path
open import Cute.Data.Nat

open ℕ

double : ℕ → ℕ
double zero = zero
double (suc n) = suc (suc (double n))
```

A definition is its type, then its clauses. `open ℕ` brings in the
operators of [`ℕ`](../api/Cute/Data/Nat.md), such as `+`.

`#normal` prints what a term computes to:

```cute
#normal double 21
```

```sh
$ .heff/bin/cute check examples/Double.ct
examples/Double.ct:10:1: 42
3 files hold
```

The three files are this one and the two it imports.

## A proof

A proposition is a type, and a proof of it is a term of that type.
`a ≡ b` is the type of proofs that `a` and `b` are equal:

```cute
double-is-sum : (n : ℕ) → double n ≡ n + n
double-is-sum zero = refl
double-is-sum (suc n) = ap suc (ap suc (double-is-sum n) ∙ add-suc n n ⁻¹)
```

- `refl` proves that a thing is equal to itself. Both sides compute to
  `0` when `n` is `zero`.
- `double-is-sum n` is the induction hypothesis: a proof is a function,
  and it may call itself on a smaller argument.
- `ap suc p` puts `suc` on both sides of `p`, `p ∙ q` is `p` then `q`,
  and `p ⁻¹` is `p` turned around.

## When it is wrong

```cute
#refuse
  double-is-odd : double 2 ≡ 5
  double-is-odd = refl
```

`#refuse` holds when what is under it does not check, and prints where
and why. Without it the same definition is an error.

```text
examples/Double.ct:18:19: refused: 0
  is not
  1
```

`double 2` and `5` were compared with the four `suc` they share taken
off.
