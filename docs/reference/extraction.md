---
title: Functions as heff
---

`#extract` writes a function as a module of
[heff](https://github.com/0xfe-project/heff), so that a function proved
right in cute can be run as an ordinary program.

```cute fragment
below : ℕ → List ℕ
below zero => nil
below (suc n) => n ∷ below n

#extract below as numbers.below to "below.hf"
```

```heff
module numbers.below

below : Int -> List Int
below n =
  if n == 0
  then []
  else (n - 1) :: (below (n - 1))
```

Several names may stand before `as`. All that they call is written too.
The file goes beside the one that says so, and only files named to
`cute check` write.

## Whether it is up to date

What is written starts with a stamp: the version of cute that wrote it,
and the SHA-256 of the text below.

```heff
-- Written by cute 0.2.0; to change it, change what it is written from.
-- sha256 e90a10cc2e7f0ce02a5a1f3c34605862093712d3d4216377d34df13c62d5b74f
```

`cute check --kept FILE...` writes nothing. It makes the text again and
fails when the one kept is another, saying why:

- it is behind what it is written from;
- it was written by another cute, and this one writes it otherwise;
- it was changed by hand;
- it is not written yet.

Run it in CI wherever such a text is kept in a repository. A change that
leaves the text as it was, as to a remark, does not make it old, and
`cute check` then leaves the file alone. A copy kept elsewhere is up to
date when its `sha256` line is that of the original.

## What becomes of each thing

| cute                                   | heff                                       |
| -------------------------------------- | ------------------------------------------ |
| `ℕ`, `ℤ`                               | `Int`, which has no bound                  |
| `Bool`, `List`, `Unit`, pairs          | the same of heff                           |
| `String`, `Rune`                       | the same of heff                           |
| what `Cute.Data.String` defines        | heff's own, such as `strRuneAt`            |
| another data type                      | a `data` of its own                        |
| a record                               | a record type, without the fields that are proofs; with a single field, that field |
| a type that is an argument             | an implicit argument                       |
| a recursive definition after `where`    | a function of its own                      |
| a proof                                | left out, or `()` inside a value           |
| `accelerate`d functions                | the operations of `Int`                    |
| an argument only some branches need    | a lazy one, `~T`, if it may take long      |
| what no result depends on: a field of a constructor, an argument | left out, unless the functions named take or give that type |
| a name heff cannot spell               | one close to it: `◌<?◌` is `below`         |

- A record that holds a type, as a `Monoid` does, cannot be written. One
  with that type fixed can: `Monoid 0 with [ .Element => ℕ ]`.
- cute computes an argument when it is needed, and heff before the call.
  The lazy arguments keep a function from computing what cute would not.
- A caller in heff has to keep what the types said in cute: a number that
  was a `ℕ` is not negative, and what a proof said of the arguments holds.
- That the heff does what the function does is not proven. The tests run
  both and compare them.

## What is refused

`#extract` says why it cannot write a function:

- it computes with paths, as `transp` does, or takes apart a type with
  paths among its constructors;
- it takes apart a type with indices;
- it holds a type as a value, or its type depends on a value;
- it uses something postulated;
- it looks at the number inside a `String`;
- it is a type or a proof, and has nothing to compute.
