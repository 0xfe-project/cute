---
title: Paths and shapes
---

In cute an equality is a path: a function from the interval `𝕀`, whose
ends are `0` and `1`.

```cute
open import Cute.Path

same {A : Type ℓ} (a : A) : a ≡ a
same i => a

mapped {A : Type ℓ} {B : Type ℓ'} (f : A → B) {a b : A} (p : a ≡ b) : f a ≡ f b
mapped i => f (p i)
```

`same` takes a point `i` of the interval and stays at `a`. `mapped`
walks along `p` and applies `f` at each step. The library calls them
`refl` and `ap`.

A point `i` of `𝕀` has `~ i`, the way back, and `i ∧ j` and `i ∨ j`,
which [The interval](interval.md) draws:

```cute
backwards {A : Type ℓ} {a b : A} (p : a ≡ b) : b ≡ a
backwards i => p (~ i)
```

Functions that agree everywhere are equal, with no axiom:

```cute
pointwise {A : Type ℓ} {B : Type ℓ'} {f g : A → B} (h : (x : A) → f x ≡ g x) : f ≡ g
pointwise i x => h x i
```

The library calls this `funExt`. It turns a proof for each `x` into the
goal, as an eliminator turns its cases into the goal, so it may stand after
`<=`, with the proof for each `x` below:

```cute
open import Cute.Data.Bool

twice-not : (λ (b : Bool) → not (not b)) ≡ (λ b → b)
twice-not <= funExt
  b <= elim b
    true => refl
    false => refl
```

Pairs are equal when their parts are. Take the point `i`, and what is wanted
is a pair, which `split` builds:

```cute
by-parts {A : Type ℓ} {B : Type ℓ'} (u v : A × B) (first : u.1 ≡ v.1) (second : u.2 ≡ v.2) : u ≡ v
by-parts i <= split
  i .1 => first i
  i .2 => second i
```

Records go the same way, with a clause for each field.

## Paths whose type changes

`a ≡ b` asks that `a` and `b` have one type. Where the type changes
along the way, say first how it changes. In `PathP (λ i → A i) x y`,
`A i` is the type at `i`, so `x` is in `A 0` and `y` in `A 1`. `x ≡ y`
is the case where `A i` stays the same.

Two vectors whose lengths are only proved equal have different types,
and `v ≡ w` cannot be written. `PathP` goes along the proof `e`:

```cute
open import Cute.Data.Nat
open import Cute.Data.Vector

same-entries {A : Type ℓ} {m n : ℕ} (e : m ≡ n) (v : Vector A m) (w : Vector A n) : Type ℓ
same-entries => PathP (λ i → Vector A (e i)) v w
```

Such a path is used like any other: at each `i` it is a vector, of
length `e i`. So one entry more in front of both keeps them equal, and
the length goes along with it:

```cute
longer {A : Type ℓ} {m n : ℕ} (e : m ≡ n) (a : A) {v : Vector A m} {w : Vector A n}
  (same : same-entries e v w)
  : same-entries (ap suc e) (a ∷ v) (a ∷ w)
longer i => a ∷ same i
```

With this step for each entry,
[`append-empty`](../api/Cute/Data/Vector.md#append-empty) proves that a
vector followed by nothing is itself, though one has length `n + 0` and
the other `n`.

`A` has to be given for every `i`, not only at the ends. A path between
two types is such a line, and any one will do:

```cute
over {C D : Type ℓ} (e : C ≡ D) (x : C) (y : D) : Type ℓ
over => PathP (e ◌) x y
```

There may be many lines from `C` to `D`, and which one is taken decides
which `x` and `y` are joined.

Paths are things too, and their type changes when an end moves. Here the
start slides along `p` to `b`, and `p` shrinks to nothing. `(p ◌ ≡ b)`
is short for `(λ j → p j ≡ b)`:

```cute
shorter {A : Type ℓ} {a b : A} (p : a ≡ b) : PathP (p ◌ ≡ b) p refl
shorter j i => p (i ∨ j)
```

| `j`     | the type  | what is there       |
| ------- | --------- | ------------------- |
| `0`     | `a ≡ b`   | `p`                 |
| between | `p j ≡ b` | what is left of `p` |
| `1`     | `b ≡ b`   | `refl`              |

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

The library calls it `p ∙ q`. Where there are many steps, write what stands
between them too:

```cute
open import Cute.Data.IntegerLaws
open ℕ

moved (a b c : ℕ) : a + (b + c) ≡ b + a + c
moved =>
  a + (b + c) ≡⟨ add-assoc a b c ⁻¹ ⟩
  a + b + c   ≡⟨ ap (◌+ c) (add-comm a b) ⟩
  b + a + c   ∎
```

Each line is a term and the proof that it is equal to the next, and `∎`
ends the chain. A wrong step is told at its own line, and `?hole` in place
of a proof shows what it has to prove.

Whatever goes from `a` to `c` when it goes from `a` to `b` and from `b` to
`c` has such chains, by two definitions. These are the ones for
equivalences, in `Cute.Equiv`:

```cute fragment
◌≃⟨◌⟩◌ (A : Type ℓ) {B : Type ℓ'} {C : Type ℓ''} (d : A ≃ B) (e : B ≃ C) : A ≃ C
◌≃⟨◌⟩◌ => composeEquiv d e

◌≃∎ (A : Type ℓ) : A ≃ A
◌≃∎ => idEquiv A

left ◌≃∎ weaker than ◌×◌ ◌→◌ ◌≡◌
right ◌≃⟨◌⟩◌ weaker than ◌×◌ ◌→◌ ◌≡◌ ◌≃∎
```

[`examples/SmallStep.ct`](https://github.com/0xfe-project/cute/blob/main/examples/SmallStep.ct)
does it for the steps of a small language.

## Shapes

A type may be made of paths as well as points. The circle is a point and
a path from it to itself:

```cute
data Circle : Type 0 where
  base : Circle
  loop : (i : 𝕀) → Circle [ i = 0 ↦ base | i = 1 ↦ base ]

around : Circle → Circle
around c <= elim c
  base => base
  (loop i) => loop (~ i)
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
