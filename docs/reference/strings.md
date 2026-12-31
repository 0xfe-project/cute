---
title: Strings
---

cute has the same `String` and `Rune` types as heff.

```cute
open import Builtin.List
open import Builtin.Rune
open import Builtin.String

open String

greeting : String
greeting => "héllo\n"

first-two : List Rune
first-two => [ 'h' , 'é' ]

#normal runes "h\xff\u{1F600}"
#normal rune-at 1 greeting
#normal joined ", " [ "a" , "b" , "c" ]
```

## What a string is

- **A string is a sequence of bytes.** A literal is encoded as UTF-8, and
  `\xNN` inserts any single byte. The contents of a file or a socket can
  therefore be a `String` without losing anything. `valid` tells you whether
  the bytes are valid UTF-8. The encoding is always UTF-8, regardless of the
  system's settings.
- **A string is not a list.** You cannot pattern match on it with `nil` and
  `◌∷◌`. `runes` converts a string to a list of runes, and `from-runes`
  converts such a list back. Programs usually work on the string directly,
  while proofs usually go through the list.
- **There is only one string type.** cute does not have separate types for
  lazy strings or byte strings.
- **`"…"` is always a `String`**, and `'…'` is always a `Rune`.

## Runes

A `Rune` is a Unicode scalar value: a code point up to U+10FFFF that is not a
surrogate. Every rune can therefore be encoded in UTF-8. `Rune.from-code n`
returns the rune with code point `n` wrapped in `some`, or `none` if `n` is
not a scalar value.

This differs from heff, where `Rune.fromInt` makes a rune from any number.
Reading a string never produces such an invalid rune.

If a string contains invalid UTF-8, `runes` replaces the invalid parts with
U+FFFD. An incomplete encoding of a rune gives one U+FFFD, and so does each
byte that cannot start a rune. The string itself is not changed.
[`Cute.Data.StringLaws`](https://0xfe-project.github.io/cute-std/api/cute/data/stringlaws/) proves that
`runes (from-runes cs)` is `cs`, and that `from-runes (runes s)` is `s` when
`s` is valid.

## Reading along

A position in a string is a number of bytes from its start.

| | |
| --- | --- |
| `rune-at i s` | the rune whose bytes start at `i`, paired with its width in bytes; the width is 0 at the end of the string |
| `byte-at i s` | the byte at `i`, or -1 at the end of the string |
| `slice i j s` | the bytes from `i` up to but not including `j`, or fewer if the string ends first |

To move to the next rune, add the width that `rune-at` returned to `i`. A
program written by `#extract` can read a whole string this way in linear
time. There is no `s ! n` for the `n`-th rune, because it would have to scan
the string from the start each time.

## Counting

There is no function called `length`, because it would be unclear what it
counts. `count-bytes` counts bytes, and `count-runes` counts runes. Neither
counts the characters a reader sees: `e\u{301}` looks like the single
character `é`, but it is two runes.

## Equality and order

`◌≟◌` tests whether two strings have the same bytes. Strings are not
normalized first, so `"é"` and `"e\u{301}"` are different. `◌<?◌` compares
byte by byte, which for valid UTF-8 is the same as comparing code points.

## Joining strings

`s ++ t` copies both strings. To join many pieces, use
`joined separator pieces`, which takes time linear in the length of the
result, as in heff. `joined "" pieces` joins them without a separator.

`Cute.Data.StringLaws` proves that `◌++◌` is associative and that `""` is
its unit on both sides. It also proves that `from-runes` turns
concatenation of lists into concatenation of strings.

## Literals

These escapes are available in literals:

| Escape | Meaning |
| --- | --- |
| `\n`, `\t`, `\r` | line feed, tab, carriage return |
| `\u{1F600}` | the rune with this hexadecimal code point |
| `\xNN` | a single byte; in strings only |
| `\"`, `\'`, `\\` | the character after the backslash |

A backslash before any other character also stands for that character, except
for `\(`. In heff `\(` starts string interpolation, which cute does not
support, so cute reports an error. A `\u{…}` that is not a Unicode scalar
value is an error too.

## Implementation

The bytes of a string are stored as a single number. A string literal is
therefore as compact as a numeral of `ℕ`, and comparing two strings is a
single step. The kernel has no special support for strings.

While cute itself computes, each step along a string copies that number, so
reading a long string is slow. Extract the function to heff for that.

`#extract` turns `String` into heff's packed strings, and each function of
`Builtin.String` into the corresponding heff function. A test runs both
versions, including on invalid UTF-8, and compares the results.
