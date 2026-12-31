---
title: A first proof
---

On this page you install cute, define a function `double`, and prove a fact
about it. The next two pages return to the same proof: the first shows how
to find it step by step, and the second explains the lemmas it uses.

## Installing

Each [release](https://github.com/0xfe-project/cute/releases) has archives
for macOS (arm64) and Linux (x64 and arm64). The commands below install the
one for macOS. On Linux, replace `macos-arm64` with `linux-x64` or
`linux-arm64`:

```sh
mkdir -p ~/.cute
curl -fsSL https://github.com/0xfe-project/cute/releases/download/v0.6.0/cute-0.6.0-macos-arm64.tar.gz |
  tar -xz -C ~/.cute --strip-components 1
export PATH="$HOME/.cute/bin:$PATH"
```

cute comes with the modules whose names begin with `Builtin`. This page needs
only those, so you can put its file in any directory.

## A function

Create a file `Double.ct` with this content:

```cute
open import Builtin.Path
open import Builtin.Nat

open ℕ

double : ℕ → ℕ
double n <= elim n
  zero => zero
  (suc n) => suc (suc (double n))
```

The first line of `double` is its type. The second, `<= elim n`, splits the
definition into cases on `n`. A natural number is either `zero` or `suc n`,
the successor of another number. So there are two cases below that line, and
each gives its result after `=>`.

The imports bring in the natural numbers and lemmas about equality. `open ℕ` lets you write `+` instead of `ℕ.+`.

To run the function, add a `#normal` command, which prints the value of a
term:

```cute
#normal double 21
```

```sh
$ cute check Double.ct
Double.ct:11:1: 42
3 files hold
```

"3 files hold" means that cute checked three files and found no mistakes:
`Double.ct` and the two files it imports.

## A proof

Computing one value does not tell us that `double` is right for every
number. We want to prove that `double n` always equals `n + n`. In cute,
this statement is a type, `double n ≡ n + n`, and a proof of it is a term of
that type. A proof for every `n` is therefore a function that takes `n` and
returns such a term. Like `double` itself, it is defined by cases:

```cute
double-is-sum : (n : ℕ) → double n ≡ n + n
double-is-sum n <= elim n
  zero => refl
  (suc n) =>
    ap suc (ap suc (double-is-sum n) ∙ add-suc n n ⁻¹)
```

For `zero`, both sides compute to `0`. `refl` proves that anything is equal
to itself, so it proves this case.

For `suc n`, the left side computes to `suc (suc (double n))` and the right
side to `suc (n + suc n)`. The proof that they are equal has three parts:

1. `double-is-sum n` proves `double n ≡ n + n`. Here the function calls
   itself on a smaller number. This is how you write a proof by induction.
2. `add-suc n n`, from `Builtin.Nat`, proves `n + suc n ≡ suc (n + n)`. We
   need this equality in the other direction, and `⁻¹` reverses it.
3. `∙` combines a proof of `a ≡ b` and a proof of `b ≡ c` into a proof of
   `a ≡ c`, and `ap suc` applies `suc` to both sides of an equality.

You do not have to come up with such a line all at once. The
[next page](holes.md) shows how to find a proof of the same fact step by
step.

## A wrong proof

Before that, it is useful to see what happens when a proof is wrong. cute
then reports an error at the place of the mistake. Normally this means that
the file is rejected. If you want to keep a wrong definition in a file as an
example, put it under `#refuse`, which tells cute to expect an error:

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

`refl` can only prove this if `double 2` and `5` compute to the same number.
`double 2` is `4`, and both `4` and `5` begin with four `suc`. cute removes
these from both sides and reports what is left: `0` on the left and `1` on
the right.
