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
curl -fsSL https://github.com/0xfe-project/cute/releases/download/v0.6.1/cute-0.6.1-macos-arm64.tar.gz |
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

## Design

- **Equality is a path**: a proof of `a ≡ b` is a function from the interval,
  with `a` at one end and `b` at the other. Function extensionality and
  univalence are theorems that compute, not axioms.
- **No tactic language**: a proof is written like a program, in clauses. After
  `<=` comes the rule that splits the goal, and after `=>` comes the answer.
- **Proofs about programs that run**: cute can write a function as C or heff,
  and can prove that C and heff functions work together correctly, based on
  their contracts.

It builds on:

- Cohen, Coquand, Huber & Mörtberg, *Cubical Type Theory: a constructive
  interpretation of the univalence axiom*,
  [arXiv:1611.02108](https://arxiv.org/abs/1611.02108): the type theory that
  cute implements, with its interval, faces and `Glue`.
- Coquand, Huber & Mörtberg, *On Higher Inductive Types in Cubical Type
  Theory*, [arXiv:1802.01170](https://arxiv.org/abs/1802.01170): higher
  inductive types, and composition divided into `transp` and `hcomp`.
- Sterling, [Project Pterodactyl](https://www.jonmsterling.com/019E/), and
  [its implementation](https://tangled.org/jonmsterling.com/project-pterodactyl):
  the syntax of clauses with `<=` and `=>`.
- McBride & McKinna, *The view from the left*,
  [doi.org/10.1017/S0956796803004829](https://doi.org/10.1017/S0956796803004829):
  the idea behind `<= elim`.

## Build from source

You need heff 0.9.1 and zig 0.17.1:

```sh
git clone https://github.com/0xfe-project/cute
cd cute
heff build
```

The result is `.heff/bin/cute`. Some tests and examples use the standard library.
`.heff/bin/cute sync` fetches it.
