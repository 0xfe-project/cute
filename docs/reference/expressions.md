---
title: Expressions
---

This page lists what can be part of an expression, apart from
[operators](operators.md) and [fields of records](records.md).

| Written             | Meaning                                                          |
| ------------------- | ---------------------------------------------------------------- |
| `f a b`             | the function `f` applied to `a` and then to `b`                  |
| `λ x y → e`         | a function; `λ` can also make a path                             |
| `A → B`             | the type of functions from `A` to `B`                            |
| `(x : A) → B`       | the same, where `B` can depend on `x`                            |
| `{x : A} → B`       | the same with an implicit argument                               |
| `A × B`             | the type of pairs                                                |
| `(x : A) × B`       | the same, where the type of the second part can depend on `x`    |
| `(a , b)`           | a pair, and `p.1` and `p.2` are its parts                        |
| `let x = e in b`    | `b`, where `x` is an abbreviation for `e`                        |
| `(e : A)`           | `e` with the type `A`                                            |
| `_`                 | a term that cute infers                                          |
| `?name`             | a [hole](../tutorial/holes.md), for a part that is not written yet |
| `Type ℓ`            | the type of types of level `ℓ`                                   |
| `a ≡ b`, `PathP A a b` | [paths](../tutorial/paths.md)                                 |
| `3`, `"text"`, `'a'`, `[ a , b ]` | literals, see below                                |

There is no pattern matching inside an expression. Use
[clauses](clauses.md) for that.

## Pairs

- `(a , b , c)` is a tuple, nested to the right. The middle part is therefore
  `p.2.1`.
- Clauses, `let` and `λ` can match on tuples: `let (a , b , c) = e in`,
  `λ (x , y) → e`. In a `let` or a `λ`, each name is an abbreviation for
  that part of the tuple.

## Literals

- The type of a numeral depends on the expected type: `0` can be in ℕ or
  ℤ, and `-1` in ℤ. `# 3` works for any type with a constructor `#◌`. In
  the same way, `∧` and `∨` combine either points of `𝕀` or booleans.
- `"a\n"` is a `String` and `'a'` is a `Rune`. The escapes are those of
  heff; see [Strings](strings.md). A `'` starts a rune only at the
  beginning of a word, so `x'` is a name.
- `[ a , b , c ]` is `a ∷ b ∷ c ∷ nil`, and `[ ]` is `nil`. Both also work
  as patterns. The expected type can be any type with constructors `nil`
  and `◌∷◌`. Put brackets around an element that is a pair, and around a
  `λ` that is not the last element.

## Faces

A face such as `i = 0` is a condition on points of the interval. A list of
faces is written `[ i = 0 ↦ a | j = 1 ↦ b ]`, which gives a value for each
face. It is used in the types of [constructors](data.md#paths-as-constructors)
and in [boxes](boxes.md).
