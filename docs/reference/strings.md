---
title: Strings
---

A `String` of cute is a `String` of heff, and a `Rune` a `Rune`.

```cute
open import Cute.Data.List
open import Cute.Data.Rune
open import Cute.Data.String

open String

greeting : String
greeting => "héllo\n"

first-two : List Rune
first-two => 'h' ∷ 'é' ∷ nil

#normal runes "h\xff\u{1F600}"
#normal rune-at 1 greeting
#normal joined ", " ("a" ∷ "b" ∷ "c" ∷ nil)
```

## What a string is

- **A string is bytes.** A literal is UTF-8, but `\xNN` puts in any byte.
  A file or a socket gives bytes, and nothing is lost by calling them a
  string. `valid` says whether they are UTF-8. The encoding is always
  UTF-8, whatever the system says.
- **It is no list.** Nothing takes it apart by `nil` and `◌∷◌`. `runes`
  gives the list, and `from-runes` a string of one. Programs do without
  the list; proofs go through it.
- **There is one type.** Not a lazy one, a fast one, or another for bytes.
- **`"…"` is always a `String`** and `'…'` always a `Rune`.

## Runes

A `Rune` is a Unicode scalar value: a code point up to U+10FFFF that is no
surrogate. So each has a form in UTF-8. `Rune.from-code n` is `some` rune,
or `none` where `n` is the number of none.

Here cute and heff differ: `Rune.fromInt` of heff makes a rune of any
number. No string ever gives such a rune.

`runes` reads what is not UTF-8 as U+FFFD, one for each longest start of a
rune's bytes, or a byte that starts none. The string keeps its bytes.
[`Cute.Data.StringLaws`](../api/Cute/Data/StringLaws.md) shows that
`runes (from-runes cs)` is `cs`, and `from-runes (runes s)` is `s` where
`s` is valid.

## Reading along

A place in a string is a number of bytes from its start.

| | |
| --- | --- |
| `rune-at i s` | the rune whose bytes start at `i`, and how many they are; 0 of them at the end |
| `byte-at i s` | the byte at `i`, or -1 at the end |
| `slice i j s` | the bytes from `i` up to `j`, as many as there are |

The next rune is at `i` plus the width that `rune-at` gave. So a program
written by `#extract` reads a whole string in linear time. There is no
`s ! n` for the `n`-th rune: it would have to walk there from the start.

## Counting

There is no `length`. `count-bytes` counts bytes and `count-runes` runes.
Neither counts what a reader sees as one character: `e\u{301}` is two
runes and looks like `é`.

## Equality and order

`◌≟◌` says whether the bytes are the same. Nothing is normalized, so `"é"`
and `"e\u{301}"` differ. `◌<?◌` compares byte by byte, which for UTF-8 is
the order of the code points.

## Putting together

`s ++ t` copies. For many pieces there is `joined between pieces`, which
as heff takes time linear in what comes out; `joined "" pieces` puts
nothing between.

`Cute.Data.StringLaws` shows that `◌++◌` is associative, that `""` is its
unit on both sides, and that `from-runes` takes one list after another to
one string before another.

## Literals

`\n`, `\t` and `\r` are a line feed, a tab and a carriage return,
`\u{1F600}` a rune by its number, and before any other character `\` is
that character: `\"`, `\'`, `\\`. `\xNN` is a byte, in strings only.
Refused are a `\u{…}` that is no scalar value and `\(`, which in heff puts
a value into a string.

## Inside

The bytes of a string are held in one number, so that a literal is as
small as a numeral of ℕ, and two are compared at once. The kernel knows
nothing of strings. Each step along a string copies that number while
cute computes, so reading a long one is work for the heff written out.

`#extract` writes a `String` as heff's, packed, and each function of
`Cute.Data.String` as heff's own. A test computes them in both, also on
bytes that are not UTF-8, and compares.
