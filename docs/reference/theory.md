---
title: Theory
---

De Morgan cubical type theory with `transp` and `hcomp`, as in Cubical
Agda.

- **Higher inductive types** take constructors with any number of points
  of `𝕀` and a boundary, and may have parameters and indices. The kernel
  finds which parameters are indices. A constructor does not fix an
  index; it takes an equation, as `cons-at` of
  [`Vector`](../api/Cute/Data/Vector.md) takes `n ≡ suc m`.
- **Universes** are not cumulative. [`Raise A`](../api/Cute/Raise.md),
  an ordinary `data`, moves a type up.
- **Levels** are variables, as in Agda. A level name in a type is a
  parameter of the definition. A level is written `ℓ`, a number,
  `ℓ + 1`, `ℓ ⊔ ℓ'` or `_`. Those not written are inferred, the least
  one if nothing settles them; a written `_` that nothing settles is an
  error.
- **`hcomp` in the universe** is a type of its own, joined to the
  matching `Glue` by a path only.
- **Faces** are interval formulas: `i ∧ ~ i` never holds, but is not
  equal to `0`.
- **Numerals** of `ℕ` are integers in the kernel. `accelerate` ties a
  definition to a built-in operation once the kernel has checked its
  recursion equations.
