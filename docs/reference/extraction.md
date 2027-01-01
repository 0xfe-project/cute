---
title: Translating to heff
---

`#extract` translates a function to
[heff](https://github.com/0xfe-project/heff). You can prove a function
correct in cute and then run it as part of an ordinary program.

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

You can list several names before `as`. All functions that they call are
included in the output. The output path is relative to the file that contains
the `#extract`. `cute check` only writes the output of files named on the
command line, not of the files they import.

## Whether it is up to date

An output file starts with a header. It contains the version of cute that
wrote the file, and the SHA-256 hash of the text below the header:

```heff
-- Written by cute 0.7.2; to change it, change what it is written from.
-- sha256 e90a10cc2e7f0ce02a5a1f3c34605862093712d3d4216377d34df13c62d5b74f
```

`cute check --kept FILE...` checks that the output files are up to date,
without writing anything. It generates the text again and compares it with
the existing file. If they differ, it fails and tells you why:

- the source has changed since the file was written;
- a different version of cute wrote the file, and this version generates
  different text;
- the file was edited by hand;
- the file does not exist yet.

If you commit output files to a repository, run this command in CI. A change
that does not affect the output, such as a change to a comment, does not make
the file out of date, and `cute check` then leaves the file as it is. If you
keep a copy of an output file somewhere else, compare the `sha256` lines to
see whether the copy is up to date.

## How cute is translated

| cute                                   | heff                                       |
| -------------------------------------- | ------------------------------------------ |
| `ℕ`, `ℤ`                               | `Int`, which is unbounded                  |
| `Bool`, `List`, `Unit`, pairs          | the corresponding types of heff            |
| `String`, `Rune`                       | the corresponding types of heff            |
| the functions of `Builtin.String`    | the corresponding functions of heff, such as `strRuneAt` |
| any other data type                    | a new `data` type                          |
| a record                               | a record type without the fields that are proofs; if only one field remains, just the type of that field |
| an argument that is a type             | an implicit argument                       |
| a recursive definition in a `where`    | a separate function                        |
| a proof                                | removed, or `()` inside a value            |
| `accelerate`d functions                | the operations of `Int`                    |
| an argument that only some branches use | a lazy argument, `~T`, if computing it may take long |
| an argument or constructor field that no result depends on | removed, unless the listed functions take or return that type |
| a name that is not valid in heff       | a similar name: `◌<?◌` becomes `below`     |

- A record that contains a type, such as `Monoid`, cannot be translated. It
  can be if the type is fixed, as in `Monoid with [ .Element => ℕ ]`.
- cute evaluates an argument when it is needed, but heff evaluates it before
  the call. Lazy arguments prevent the heff code from computing values that
  cute would not compute.
- heff does not check the conditions that the types expressed in cute. The
  caller must make sure that they hold: an `Int` that was a `ℕ` must not be
  negative, and the arguments must satisfy the conditions whose proofs were
  removed.
- There is no proof that the heff code behaves like the original function. The
  tests run both and compare the results.

## What is refused

`#extract` reports an error with the reason if a function cannot be
translated. This happens if the function:

- computes with paths, for example with `transp`, or matches on a type with
  path constructors;
- matches on an indexed type;
- uses a type as a value, or has a type that depends on a value;
- uses a postulate;
- accesses the number that represents a `String`;
- is a type or a proof, so there is nothing to compute.
