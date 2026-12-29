# cute

A proof assistant for cubical type theory, written in [heff](https://github.com/0xfe-project/heff). Programs proved correct in it can be written out as C.

Documentation: <https://0xfe-project.github.io/cute/>, of the latest release. That of
main is at <https://0xfe-project.github.io/cute/dev/>.

## Install

Archives for macOS (arm64) and Linux (x64, arm64) are with each
[release](https://github.com/0xfe-project/cute/releases). Put `macos-arm64`,
`linux-x64` or `linux-arm64` for the platform:

```sh
mkdir -p ~/.cute
curl -fsSL https://github.com/0xfe-project/cute/releases/download/v0.2.0/cute-0.2.0-macos-arm64.tar.gz |
  tar -xz -C ~/.cute --strip-components 1
export PATH="$HOME/.cute/bin:$PATH"
```

The library comes with it, so `cute check FILE.ct` works in any directory.

From source, with heff 0.9.0:

```sh
git clone https://github.com/0xfe-project/cute
cd cute
heff build
```

This makes `.heff/bin/cute`.

## The grammar

cute reads its own files by a parser written in cute, with the library in
`lib/Cute/Parsing`. `src/Grammar/Cute.ct` is the grammar of `.ct` files,
`src/Grammar/Package.ct` that of `package.hf`, and `src/Grammar/Forms.ct` that
of the requests of `cute serve`. `src/Grammar/Extract.ct` writes them as heff to `src/cute/syntax/parts.hf`, which is kept so that heff alone can
build cute. To change the grammar:

```sh
.heff/bin/cute check src/Grammar/Extract.ct
heff build
```

The first line is the present cute checking the new grammar and writing it, so
the grammar must be written in what the present cute reads. A new way to write
something takes two steps: add it to the grammar and build, then use it in the
grammar. If a build no longer reads the grammar, take `parts.hf` back from git
and build again. CI checks by `cute check --kept` that `parts.hf` is up to date.

## Example

`Double.ct`:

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

```sh
$ cute check Double.ct
Double.ct:16:1: 42
3 files hold
```
