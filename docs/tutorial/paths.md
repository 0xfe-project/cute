---
title: Paths and shapes
---

In cute an equality is a path: a function from the interval `𝕀`, whose
ends are `0` and `1`.

```cute
open import Cute.Path

same {A : Type ℓ} (a : A) : a ≡ a
same i = a

mapped {A : Type ℓ} {B : Type ℓ'} (f : A → B) {a b : A} (p : a ≡ b) : f a ≡ f b
mapped i = f (p i)
```

`same` takes a point `i` of the interval and stays at `a`. `mapped`
walks along `p` and applies `f` at each step. The library calls them
`refl` and `ap`.

Dimensions have `~ i`, the way back, and `i ∧ j` and `i ∨ j`, which
[The interval](interval.md) draws:

```cute
backwards {A : Type ℓ} {a b : A} (p : a ≡ b) : b ≡ a
backwards i = p (~ i)
```

Functions that agree everywhere are equal, with no axiom:

```cute
pointwise {A : Type ℓ} {B : Type ℓ'} {f g : A → B} (h : (x : A) → f x ≡ g x) : f ≡ g
pointwise i x = h x i
```

## Boxes

To join two paths, make a box with a floor and walls, and take its lid:

```cute
joined {A : Type ℓ} {a b c : A} (p : a ≡ b) (q : b ≡ c) : a ≡ c
joined i <= box
  i = 0 ↦ refl
  i = 1 ↦ q
  ────────────
  p i
```

Below the line is the floor, the path `p`. Above it are the walls: at
`i = 0` nothing moves, and at `i = 1` the wall goes along `q`. The lid
goes from `a` to `c`. Type `___` for the line, and `cute fmt` draws it.

## Shapes

A type may be made of paths as well as points. The circle is a point and
a path from it to itself:

```cute
data Circle : Type 0 where
  base : Circle
  loop : (i : 𝕀) → Circle [ i = 0 ↦ base | i = 1 ↦ base ]

around : Circle → Circle
around base = base
around (loop i) = loop (~ i)
```

A function out of the circle says where the point goes and where the
path goes. The library proves with
[`Cute.HITs.Circle`](../api/Cute/HITs/Circle.md) that the loops of the
circle are the integers, and with
[`Cute.Theorem.Hopf`](../api/Cute/Theorem/Hopf.md) and
[`Cute.Theorem.Freudenthal`](../api/Cute/Theorem/Freudenthal.md) facts
about spheres.

## Equal types

Types that are equivalent are equal, and
[`Cute.Univalence`](../api/Cute/Univalence.md) proves it. `transport`
along such a path computes.
