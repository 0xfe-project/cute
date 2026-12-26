# cute

A proof assistant for cubical type theory, written in [heff](https://github.com/0xfe-project/heff). Programs proved correct in it can be written out as heff or C.

Documentation: <https://0xfe-project.github.io/cute/>

## Install

With heff 0.8.3:

```sh
git clone https://github.com/0xfe-project/cute
cd cute
heff build
```

This makes `.heff/bin/cute`.

## Example

`Double.ct`:

```agda
open import Cute.Path
open import Cute.Data.Nat

open ℕ

double : ℕ → ℕ
double zero = zero
double (suc n) = suc (suc (double n))

double-is-sum : (n : ℕ) → double n ≡ n + n
double-is-sum zero = refl
double-is-sum (suc n) = ap suc (ap suc (double-is-sum n) ∙ add-suc n n ⁻¹)

#normal double 21
```

```sh
$ .heff/bin/cute check Double.ct
Double.ct:14:1: 42
3 files hold
```
