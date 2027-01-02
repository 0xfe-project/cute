---
title: Boxes
---

A box is a notation for `hcomp`. The walls are above the line and the floor
is below it, and the result is the missing lid:

```cute
open import Builtin.Path

joined {A : Type ℓ} {a b c : A} (p : a ≡ b) (q : b ≡ c) : a ≡ c
joined i <= box
  i = 0 ↦ refl
  i = 1 ↦ q
  ────────────
  p i
```

Each wall is a path that starts at the floor. With `box j`, the variable
`j` runs along the walls, and you write each wall as a term that can use
`j`.

To stack boxes, add another line with more walls above it. The lid of the
lower box is then the floor of the upper one.

To use a box inside an expression, give it a name after `where`:

```cute
twofold {A : Type ℓ} {a b c : A} (p : a ≡ b) (q : b ≡ c) : Path (A × A) (a , a) (c , c)
twofold i => lid i , lid i
  where
    lid : _ ≡ _
    lid i <= box
      i = 0 ↦ refl
      i = 1 ↦ q
      ────────────
      p i
```

Messages show the lid as `hcomp {A} (λ j → [ … ]) floor`.
