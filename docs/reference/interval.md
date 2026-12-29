---
title: The interval
---

How to combine places on the interval `𝕀`, and which path or square each
combination gives. What a path is, and `PathP`, are explained in
[Paths and shapes](../tutorial/paths.md).

Besides the ends `0` and `1` there are three operations:

| Written | Is                    | At the ends                    |
| ------- | --------------------- | ------------------------------ |
| `~ i`   | the place opposite    | `~ 0` is `1`, `~ 1` is `0`     |
| `i ∧ j` | the lesser of the two | `0 ∧ i` is `0`, `1 ∧ i` is `i` |
| `i ∨ j` | the greater           | `0 ∨ i` is `i`, `1 ∨ i` is `1` |

There is no way to ask whether a place is `0`, or to take half of it.

## Squares from one path

A point for each `i` and `j` fills a square. In the drawings `i` goes to
the right and `j` goes up, so the left edge is where `i` is `0` and the
bottom edge is where `j` is `0`.

`p (i ∧ j)` stays at `a` along the bottom and is all of `p` along the
top:

```tikzcd
[sep=large]
{} &[-1.5em] a \arrow[r, "p\,i"] \arrow[rd, phantom, "p\,(i \wedge j)"] & b \\
{} \arrow[u, dotted, "j"] & a \arrow[u, equal] \arrow[r, equal] & a \arrow[u, "p\,j"'] \\[-1.5em]
& {} \arrow[r, dotted, "i"'] & {}
```

```cute
open import Cute.Path

growing {A : Type ℓ} {a b : A} (p : a ≡ b)
  : PathP (a ≡ p ◌) refl p
growing j i => p (i ∧ j)
```

As a `PathP` it leads from the bottom edge, `refl`, to the top edge,
`p`. At height `j` the path from left to right goes from `a` to `p j`,
so its type is `a ≡ p j`. `(a ≡ p ◌)` is short for `(λ j → a ≡ p j)`.
`j` is the first argument because it chooses the path, and `i` is then a
place on that path.

`p (i ∨ j)` is all of `p` along the bottom and stays at `b` along the
top:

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

Work out what each edge has to be, and look for the row that has them:

|               | left, `i = 0` | right, `i = 1` | bottom, `j = 0` | top, `j = 1` |
| ------------- | ------------- | -------------- | --------------- | ------------ |
| `p (i ∧ j)`   | `a`           | `p j`          | `a`             | `p i`        |
| `p (i ∨ j)`   | `p j`         | `b`            | `p i`           | `b`          |
| `p (~ i ∧ j)` | `p j`         | `a`            | `a`             | `p (~ i)`    |
| `p (~ i ∨ j)` | `b`           | `p j`          | `p (~ i)`       | `b`          |

A square whose edges come from different paths is not among these. Build
it with a [box](../tutorial/paths.md#boxes).

## Laws

These hold by computing, along with those in the first table:

- `~ (~ i)` is `i`.
- `~ (i ∧ j)` is `~ i ∨ ~ j`, and `~ (i ∨ j)` is `~ i ∧ ~ j`.

`i ∧ ~ i` is not `0`. It is `0` at both ends, but not in between, so
`p (i ∧ ~ i)` leaves `a` and comes back:

```cute
out-and-back {A : Type ℓ} {a b : A} (p : a ≡ b) : a ≡ a
out-and-back i => p (i ∧ ~ i)
```

## Conditions on a place

`i = 0 ↦ u` says that something is `u` where `i` is `0`. The sides of a
[box](../tutorial/paths.md#boxes) and the ends of a path in a
[data type](../tutorial/paths.md#shapes) are given this way.

`transp A r a` carries `a` along the types `A`, and where `r` is `1` it
leaves `a` as it is. [Built in](../api/Built-in.md) has a drawing.
