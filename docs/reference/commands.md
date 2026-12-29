---
title: Commands
---

| Command                      | What it does                                                                                           |
| ---------------------------- | ------------------------------------------------------------------------------------------------------ |
| `cute check FILE...`         | checks the files and all they import, and writes the texts the files [`#write`](programs.md#writing-c) and [`#extract`](extraction.md) |
| `cute check --kept FILE...`  | checks the files, writes nothing, and fails if a text they write is [not up to date](extraction.md#whether-it-is-up-to-date) |
| `cute check --times FILE...` | checks the files, and says which definitions [took long](#where-the-time-goes)                             |
| `cute fmt FILE...`           | draws the line above the floor of each box as wide as the box                                          |
| `cute get`                   | fetches the packages `cute.mod` requires: see [Packages](packages.md)                                  |
| `cute get PACKAGE[@VERSION]` | requires a package, at its newest version unless one is given, and fetches it                          |
| `cute serve`                 | answers requests, one s-expression for each: see [Talking to cute](server.md)                          |
| `cute doc DIRECTORY FILE...` | writes a page of Markdown for each file: its definitions and their types                               |
| `cute version`               | prints which cute it is                                                                                |
| `cute help [COMMAND]`        | says how a command is used                                                                             |
| `cute completions SHELL`     | prints a completion script for fish, bash or zsh                                                       |

`check` ends with 0 when everything holds, and with 1 when there is a
mistake or a hole. A message starts with where it is,
`FILE:LINE:COLUMN:`. When all holds, it says which
[postulates](trust.md#postulates) and contracts each file rests on.

## Where the time goes

With `--times`, `check` first lists each definition that took 10 ms or
more, the slowest first, and ends the list with the time for reading the
files and for checking them:

```
lib/Cute/Theorem/Primes.ct:183:1: prime-divisor took 190ms
read in 40ms, checked in 5.2s
```

`#normal`, `#extract` and the other statements are timed too. It is the
time on the clock, so what else the machine does counts in. A definition
is evaluated when it is first needed, and that counts for the one that
needed it.

## Examples in Markdown

A file may be Markdown, as in `cute check docs/tutorial/paths.md`. What
stands in its fences marked `cute` is checked, as one file from top to
bottom, and a message names the line of the Markdown. `cute doc` copies
the page with each example shown as in the pages of a library: names
link to their definitions, and a box can be drawn.

## Pages of a library

`cute doc docs/api $(find lib -name '*.ct')` makes the API pages of this
site. A page has each definition with its type as written, and links
each name in it to its own page. Lines of `-- ` right above a definition
are its description, and those at the top of a file with an empty line
or an import below are the module's.
