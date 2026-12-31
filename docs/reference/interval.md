---
title: The interval
---

This page describes how to combine points of the interval `𝕀`, and which path
or square each combination gives. [Paths and shapes](../tutorial/paths.md)
explains what a path is and how `PathP` works.

The interval has two endpoints, `0` and `1`, and three operations:

| Written | Meaning                     | At the endpoints               |
| ------- | --------------------------- | ------------------------------ |
| `~ i`   | the opposite point          | `~ 0` is `1`, `~ 1` is `0`     |
| `i ∧ j` | the smaller of the two      | `0 ∧ i` is `0`, `1 ∧ i` is `i` |
| `i ∨ j` | the larger of the two       | `0 ∨ i` is `i`, `1 ∨ i` is `1` |

You cannot test whether a point is `0`, and you cannot halve it.

## Squares from one path

An expression that depends on two points `i` and `j` describes a square. In
the drawings `i` goes to the right and `j` goes up, so the left edge is where
`i` is `0`, and the bottom edge is where `j` is `0`.

`p (i ∧ j)` is constantly `a` along the bottom edge, and it is `p` along the
top edge:

```tikzcd
[sep=large]
{} &[-1.5em] a \arrow[r, "p\,i"] \arrow[rd, phantom, "p\,(i \wedge j)"] & b \\
{} \arrow[u, dotted, "j"] & a \arrow[u, equal] \arrow[r, equal] & a \arrow[u, "p\,j"'] \\[-1.5em]
& {} \arrow[r, dotted, "i"'] & {}
```

```cute
open import Builtin.Path

growing {A : Type ℓ} {a b : A} (p : a ≡ b)
  : PathP (a ≡ p ◌) refl p
growing j i => p (i ∧ j)
```

This `PathP` goes from the bottom edge, `refl`, to the top edge, `p`. At
height `j`, the path from left to right goes from `a` to `p j`, so its type
is `a ≡ p j`. `(a ≡ p ◌)` is short for `(λ j → a ≡ p j)`. The first argument
is `j` because it selects one of these paths. The second argument `i` is then
a point on that path.

`p (i ∨ j)` is `p` along the bottom edge, and it is constantly `b` along the
top edge:

```tikzcd
[sep=large]
{} &[-1.5em] b \arrow[r, equal] \arrow[rd, phantom, "p\,(i \vee j)"] & b \\
{} \arrow[u, dotted, "j"] & a \arrow[u, "p\,j"] \arrow[r, "p\,i"'] & b \arrow[u, equal] \\[-1.5em]
& {} \arrow[r, dotted, "i"'] & {}
```

```cute
shrinking {A : Type ℓ} {a b : A} (p : a ≡ b)
  : PathP (p ◌ ≡ b) p refl
shrinking j i => p (i ∨ j)
```

## Finding a square by its edges

If you know which edges a square needs, look for them in this table:

|               | left, `i = 0` | right, `i = 1` | bottom, `j = 0` | top, `j = 1` |
| ------------- | ------------- | -------------- | --------------- | ------------ |
| `p (i ∧ j)`   | `a`           | `p j`          | `a`             | `p i`        |
| `p (i ∨ j)`   | `p j`         | `b`            | `p i`           | `b`          |
| `p (~ i ∧ j)` | `p j`         | `a`            | `a`             | `p (~ i)`    |
| `p (~ i ∨ j)` | `b`           | `p j`          | `p (~ i)`       | `b`          |

The table only covers squares made from a single path. If the edges come from
different paths, build the square with a [box](../tutorial/paths.md#boxes).

## Laws

These equations hold by computation, like those in the first table:

- `~ (~ i)` is `i`.
- `~ (i ∧ j)` is `~ i ∨ ~ j`, and `~ (i ∨ j)` is `~ i ∧ ~ j`.

However, `i ∧ ~ i` is not equal to `0`. It is `0` at both endpoints, but not
in between. The path `p (i ∧ ~ i)` therefore leaves `a` and comes back to it:

```cute
out-and-back {A : Type ℓ} {a b : A} (p : a ≡ b) : a ≡ a
out-and-back i => p (i ∧ ~ i)
```

## Conditions on a point

`i = 0 ↦ u` means that something is equal to `u` when `i` is `0`. This
notation gives the sides of a [box](../tutorial/paths.md#boxes), and the
endpoints of a path constructor in a
[data type](../tutorial/paths.md#shapes).

`transp A r a` transports `a` along the line of types `A`. When `r` is `1`,
the result is `a` itself. [Primitives](../api/Primitives.md) has a drawing.
