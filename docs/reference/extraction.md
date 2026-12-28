---
title: Functions as heff
---

`#extract` writes a function as a module of
[heff](https://github.com/0xfe-project/heff), so that a function proved
right in cute can be run as an ordinary program.

```cute fragment
below : ℕ → List ℕ
below zero = nil
below (suc n) = n ∷ below n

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

## What becomes of each thing

| cute                                   | heff                                       |
| -------------------------------------- | ------------------------------------------ |
| `ℕ`, `ℤ`                               | `Int`, which has no bound                  |
| `Bool`, `List`, `Unit`, pairs          | the same of heff                           |
| another data type                      | a `data` of its own                        |
| a type that is an argument             | an implicit argument                       |
| a proof                                | left out, or `()` inside a value           |
| `accelerate`d functions                | the operations of `Int`                    |
| an argument only some branches need    | a lazy one, `~T`, if it may take long      |
| a name heff cannot spell               | one close to it: `◌<?◌` is `below`         |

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
- it is a type or a proof, and has nothing to compute.
