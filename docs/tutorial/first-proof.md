---
title: A first proof
---

## Installing

Archives for macOS (arm64) and Linux (x64, arm64) are with each
[release](https://github.com/0xfe-project/cute/releases). Put
`macos-arm64`, `linux-x64` or `linux-arm64` for the platform:

```sh
mkdir -p ~/.cute
curl -fsSL https://github.com/0xfe-project/cute/releases/download/v0.3.0/cute-0.3.0-macos-arm64.tar.gz |
  tar -xz -C ~/.cute --strip-components 1
export PATH="$HOME/.cute/bin:$PATH"
```

The library comes with it, so `cute check FILE.ct` works in any
directory.

## A function

Write `Double.ct`:

```cute
open import Cute.Path
open import Cute.Data.Nat

open ℕ

double : ℕ → ℕ
double n <= elim n
  zero => zero
  (suc n) => suc (suc (double n))
```

A definition is its type, then its clauses. `<= elim n` takes `n` apart:
below it stands a clause for each way to make a number. `open ℕ` brings in the
operators of [`ℕ`](../api/Cute/Data/Nat.md), such as `+`.

`#normal` prints what a term computes to:

```cute
#normal double 21
```

```sh
$ cute check Double.ct
Double.ct:10:1: 42
3 files hold
```

The three files are this one and the two it imports.

## A proof

A proposition is a type, and a proof of it is a term of that type.
`a ≡ b` is the type of proofs that `a` and `b` are equal:

```cute
double-is-sum : (n : ℕ) → double n ≡ n + n
double-is-sum n <= elim n
  zero => refl
  (suc n) =>
    ap suc (ap suc (double-is-sum n) ∙ add-suc n n ⁻¹)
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
  double-is-odd => refl
```

`#refuse` holds when what is under it does not check, and prints where
and why. Without it the same definition is an error.

```text
Double.ct:19:19: refused: 0
  is not
  1
```

`double 2` and `5` were compared with the four `suc` they share taken
off.
