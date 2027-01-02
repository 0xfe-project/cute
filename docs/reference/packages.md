---
title: Packages
---

A package is a directory with a `cute.mod` file. Other packages can import
the modules in its `lib/` directory, but not those in `examples/`, `test/`
and `src/`. You do not need a package for a file that imports only modules
whose names begin with `Builtin`, because those come with cute.

## Making a package

`cute init proofs` makes a new directory `proofs` with a package in it. It
writes this `cute.mod` and makes the directory `lib`:

```
package proofs
cute 0.7.3

require std 0.1.1 from github.com/0xfe-project/cute-std
```

The name of a package can be longer than that of its directory:
`cute init example.org/proofs` also makes the directory `proofs`. Without a
name, `cute init` makes the current directory a package and calls it like the
directory. `std` is the
[standard library](https://0xfe-project.github.io/cute-std/), whose modules
have names that begin with `Cute`. Run `cute sync` to download it. If you do
not need it, delete the line.

## What cute.mod says

This `cute.mod` uses every kind of line:

```
package example.org/middle
cute 0.3.0

require example.org/bottom 0.1.0

replace example.org/bottom ../bottom
```

| Line                     | Meaning                                                                             |
| ------------------------ | ----------------------------------------------------------------------------------- |
| `package NAME`           | the name of this package, usually its git URL without `https://`                    |
| `cute VERSION`           | the oldest version of cute that the package supports                                |
| `require NAME VERSION`   | a package that this one imports from, at this version or a newer one                |
| `require NAME VERSION from PATH` | the same for a package whose name is not its git URL                        |
| `replace NAME DIRECTORY` | uses a local directory for that package, so that you can work on both at once       |

The `package` and `cute` lines are required and can appear only once. A
comment starts with `--`. `replace` lines have an effect only in the
package you are working in. They are ignored in the packages it requires.

If your version of cute is too old for the package, you get an error:

```
cute.mod:2:1: error[C1005]: this package is for cute 0.3.0 or newer, and this is cute 0.2.0
  help: install a newer version of cute
```

## Names and locations

A package can have a name that is shorter than its git URL. For example, a
package at `https://example.org/cute-tools` can start its `cute.mod` with
`package tools`. Packages that require it write both, without `https://`:

```
require tools 0.1.0 from example.org/cute-tools
```

`cute get example.org/cute-tools` writes this line for you. All packages in
a project have to agree on where a name comes from. If two of them require
`tools` from different places, you get an error.

## Fetching what a package requires

`cute sync` downloads the required packages:

```sh
cute sync                           # what cute.mod requires
cute get example.org/bottom         # require the newest version, and fetch it
cute get example.org/bottom@0.1.0   # require this version, and fetch it
```

You need git, because cute uses it to download packages. Version `0.1.0` of
a package is the git tag `v0.1.0`. If two packages require different
versions of a third one, the newer version is used for both. `cute check`
does not download anything; it only reports which packages are missing.

`cute sync` and `cute get` also write `cute.sum`, which records the contents of each
version. Commit it together with `cute.mod`. If someone later moves the tag
of a version to different contents, both report an error.

Downloaded packages are stored in `~/.cache/cute/mod`, or in the directory
given by `CUTE_MODCACHE`. Each version is downloaded only once, and without
its git history. If everything is already there, cute does not contact the
server at all.

A CI job usually starts on an empty machine and would download everything
again each time. To avoid this, cache the directory. In GitHub Actions:

```yaml
- uses: actions/cache@v4
  with:
    path: ~/.cache/cute/mod
    key: cute-${{ hashFiles('cute.sum') }}
    restore-keys: cute-
```
