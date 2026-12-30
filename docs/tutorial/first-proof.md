---
title: A first proof
---

On this page you install cute, define a function `double`, and prove a
fact about it. The next two pages come back to the same proof: first to
see how one finds it, then to see what it is made of.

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

The first line of `double` is its type. The second, `<= elim n`, splits
the definition into cases on `n`. A natural number is either `zero` or
`suc n`, the successor of another number, so there are two cases below
it, and each gives its result after `=>`.

The imports bring in the library's natural numbers and its lemmas about
equality. `open ℕ` lets you write `+` instead of `ℕ.+`.

To run the function, ask for the value of a term with `#normal`:

```cute
#normal double 21
```

```sh
$ cute check Double.ct
Double.ct:11:1: 42
3 files hold
```

"Hold" means that everything in the file was checked. The three files
are `Double.ct` and the two it imports.

## A proof

`double n` should be the same as `n + n`. In cute that statement is a
type, `double n ≡ n + n`, and proving it means writing a term of that
type. A proof for every `n` is therefore a function that takes `n` and
returns such a term. It is written like `double` itself, by cases:

```cute
double-is-sum : (n : ℕ) → double n ≡ n + n
double-is-sum n <= elim n
  zero => refl
  (suc n) =>
    ap suc (ap suc (double-is-sum n) ∙ add-suc n n ⁻¹)
```

For `zero`, both sides compute to `0`. `refl` proves that anything is
equal to itself, so it is enough.

For `suc n`, the left side computes to `suc (suc (double n))` and the
right side to `suc (n + suc n)`. Three pieces close the gap:

1. `double-is-sum n` proves `double n ≡ n + n`. The function calls
   itself on a smaller number, which is how induction is written.
2. `add-suc n n`, from the library, proves `n + suc n ≡ suc (n + n)`. We
   need it from right to left, and `⁻¹` turns it around.
3. `∙` joins two proofs end to end, and `ap suc` applies `suc` to both
   sides of an equality.

You are not expected to come up with that line in one go. The
[next page](holes.md) finds a proof of the same fact step by step.

## A wrong proof

If a proof is wrong, the file does not check, and cute says where. To
keep a wrong definition in a file as an example, put it under `#refuse`,
which demands that it fails:

```cute
#refuse
  double-is-odd : double 2 ≡ 5
  double-is-odd => refl
```

```text
Double.ct:21:20: refused[C0301]: 0
  is not equal to
  1
```

`refl` would need `double 2` and `5` to be the same number. Both start
with four `suc`; cute removes those and reports what is left, `0`
against `1`.
