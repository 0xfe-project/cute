# cute

A proof assistant for cubical type theory. Programs proved correct in it can
be written out as C or as [heff](https://github.com/0xfe-project/heff), the
language cute itself is written in.

`Double.ct` defines a function, proves what it does, and runs it:

```agda
open import Cute.Path
open import Cute.Data.Nat

open ℕ

double : ℕ → ℕ
double n <= elim n
  zero => zero
  (suc n) => suc (suc (double n))

double-is-sum : (n : ℕ) → double n ≡ n + n
double-is-sum n <= elim n
  zero => refl
  (suc n) => ap suc (ap suc (double-is-sum n) ∙ add-suc n n ⁻¹)

#normal double 21
```

`cute check` checks the proof and prints what `#normal` asks for:

```sh
$ cute check Double.ct
Double.ct:16:1: 42
3 files hold
```

The [tutorial](https://0xfe-project.github.io/cute/tutorial/first-proof/)
explains this example and goes on from there.

## Install

For macOS on arm64:

```sh
mkdir -p ~/.cute
curl -fsSL https://github.com/0xfe-project/cute/releases/download/v0.2.0/cute-0.2.0-macos-arm64.tar.gz |
  tar -xz -C ~/.cute --strip-components 1
export PATH="$HOME/.cute/bin:$PATH"
```

On Linux, put `linux-x64` or `linux-arm64` in place of `macos-arm64`. The
library comes with it, so `cute check FILE.ct` works in any directory.

## Documentation

<https://0xfe-project.github.io/cute/> has the tutorial, the reference and the
library. [CHANGELOG.md](CHANGELOG.md) says what each release changes.

## Build from source

With heff 0.9.0 and zig 0.17.1:

```sh
git clone https://github.com/0xfe-project/cute
cd cute
heff build
```

This makes `.heff/bin/cute`.
