# cute

A proof assistant for cubical type theory, written in [heff](https://github.com/0xfe-project/heff). Programs proved correct in it can be written out as C.

Documentation: <https://0xfe-project.github.io/cute/>

## Install

Archives for macOS (arm64) and Linux (x64, arm64) are with each
[release](https://github.com/0xfe-project/cute/releases). Put `macos-arm64`,
`linux-x64` or `linux-arm64` for the platform:

```sh
mkdir -p ~/.cute
curl -fsSL https://github.com/0xfe-project/cute/releases/download/v0.1.0/cute-0.1.0-macos-arm64.tar.gz |
  tar -xz -C ~/.cute --strip-components 1
export PATH="$HOME/.cute/bin:$PATH"
```

The library comes with it, so `cute check FILE.ct` works in any directory.

From source, with heff 0.8.4:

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
$ cute check Double.ct
Double.ct:14:1: 42
3 files hold
```
