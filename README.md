# cute

cute is a proof assistant for cubical type theory. It can translate programs
that you have proved correct into C or into
[heff](https://github.com/0xfe-project/heff), the language in which cute
itself is written.

`Double.ct` defines a function, proves a fact about it, and runs it:

```agda
open import Builtin.Path
open import Builtin.Nat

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

`cute check` checks the proof and prints the value that `#normal` asks for:

```sh
$ cute check Double.ct
Double.ct:16:1: 42
3 files hold
```

The [tutorial](https://0xfe-project.github.io/cute/docs/tutorial/first-proof/)
explains this example step by step and continues from there.

## Install

On macOS with an arm64 processor, run:

```sh
mkdir -p ~/.cute
curl -fsSL https://github.com/0xfe-project/cute/releases/download/v0.6.0/cute-0.6.0-macos-arm64.tar.gz |
  tar -xz -C ~/.cute --strip-components 1
export PATH="$HOME/.cute/bin:$PATH"
```

On Linux, replace `macos-arm64` with `linux-x64` or `linux-arm64`. You can
then check a file that imports only `Builtin` in any directory. To use the
standard library, make a
[package](https://0xfe-project.github.io/cute/docs/reference/packages/).

## Documentation

- [Tutorial and reference](https://0xfe-project.github.io/cute/docs/)
- [Standard library](https://0xfe-project.github.io/cute-std/)
- [Changes in each release](CHANGELOG.md)

## Build from source

You need heff 0.9.1 and zig 0.17.1:

```sh
git clone https://github.com/0xfe-project/cute
cd cute
heff build
```

The result is `.heff/bin/cute`. Some tests and examples use the standard library.
`.heff/bin/cute sync` fetches it.
