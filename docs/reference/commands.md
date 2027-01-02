---
title: Commands
---

| Command                        | What it does                                                                                                                            |
| ------------------------------ | --------------------------------------------------------------------------------------------------------------------------------------- |
| `cute check [FILE...]`         | checks the files and everything they import, and writes the output of [`#write`](definitions.md#other-statements) and [`#extract`](extraction.md) |
| `cute check --kept`            | checks the files without writing anything, and fails if their output files are [not up to date](extraction.md#whether-it-is-up-to-date) |
| `cute check --times`           | checks the files and shows which definitions [took long](#where-the-time-goes)                                                          |
| `cute fmt [FILE...]`           | makes the line above the floor of each box as wide as the box, and writes `M .unit` as `M.unit`                                         |
| `cute init [NAME]`             | makes a package that uses the standard library, in a new directory `NAME` or in the current one: see [Packages](packages.md#making-a-package)                      |
| `cute sync`                    | fetches the packages listed in `cute.mod`: see [Packages](packages.md)                                                                  |
| `cute get PACKAGE[@VERSION]`   | adds a package to `cute.mod` and fetches it; without a version, it uses the newest one                                                  |
| `cute serve`                   | runs a server for editors that answers requests as s-expressions: see [Server for editors](server.md)                                      |
| `cute doc DIRECTORY [FILE...]` | writes a Markdown page for each file, with its definitions and their types                                                              |
| `cute doc --link NAME=URL …`   | links to the pages at `URL` for modules whose names begin with `NAME`, such as those of another package                                 |
| `cute version`                 | prints the version of cute                                                                                                              |
| `cute help [COMMAND]`          | explains how to use a command                                                                                                           |
| `cute completions SHELL`       | prints a completion script for fish, bash or zsh                                                                                        |

Without files, `check`, `fmt` and `doc` use every cute file under `lib`
in the package that contains the current directory.

`check` exits with status 0 if everything is correct, and with status 1
if there is an error or an unfilled hole. Each message starts with its
location, `FILE:LINE:COLUMN:`. Every error also has a code, such as
`C0301`, which the [list of errors](errors.md) explains. If everything
is correct, `check` also lists the [postulates](trust.md#postulates) and
contracts that each file depends on.

## Where the time goes

With `--times`, `check` first lists every definition that took 10 ms or
more, slowest first. The last line shows the total time for reading and
for checking the files:

```
lib/Primes.ct:183:1: prime-divisor took 190ms
read in 40ms, checked in 5.2s
```

Statements such as `#normal` and `#extract` are timed too. The times are
wall clock times, so other programs running on the machine affect them.
A definition is evaluated when it is first needed, and that time is
counted for the definition that needed it.

## Examples in Markdown

`check` also accepts Markdown files, as in
`cute check docs/tutorial/paths.md`. It checks all code blocks marked
`cute` as one file, from top to bottom. Messages refer to lines of the
Markdown file. `cute doc` copies the page and renders its examples like
the code in the pages of a library: names link to their definitions, and
boxes can be shown as drawings.

## Pages of a library

`cute doc docs/api` generates the API pages of this site. Each page
shows the definitions of one file with their types as written, and names
link to where they are defined.

Comments that start with `-- ` directly above a definition become its
description. Comments at the top of a file describe the module if an
empty line or an import follows them.
