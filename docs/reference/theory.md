---
title: Type theory
---

cute implements De Morgan cubical type theory with `transp` and `hcomp`.

- **Higher inductive types** can have parameters and indices. A constructor
  can take any number of points of `𝕀` and have a boundary. The kernel
  finds out which parameters are indices. A constructor cannot fix the
  value of an index directly. It takes an equation instead: `cons-at` of
  [`Vector`](https://0xfe-project.github.io/cute-std/api/cute/data/vector/), for example, takes a proof of
  `n ≡ suc m`. See [Data types](data.md).
- **Universes** are not cumulative. To move a type to a higher universe,
  use [`Raise A`](https://0xfe-project.github.io/cute-std/api/cute/raise/), which is an ordinary `data` type.
- **Levels** can be variables. A level name in a type becomes a parameter
  of the definition. A level is written as `ℓ`, a number,
  `ℓ + 1`, `ℓ ⊔ ℓ'` or `_`. Levels that you leave out are inferred. If a
  level cannot be inferred, you get an error and have to write it.
- **`hcomp` in the universe** is a separate type. It is connected to the
  matching `Glue` type by a path, but the two are not definitionally equal.
- **Faces** are formulas on the interval. `i ∧ ~ i` is never satisfied, but
  it is not definitionally equal to `0`.
- **Numerals** of `ℕ` are stored as integers in the kernel. `accelerate`
  makes a definition use a built-in operation, after the kernel has checked
  that the operation satisfies its recursion equations.
