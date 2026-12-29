---
title: Packages
---

A package is a directory with a `cute.mod`. Its modules are in `lib/`,
and what others do not get is in `examples/`, `test/` and `src/`. A file
that imports only what comes with cute needs no package.

```
package example.org/middle
cute 0.3.0

require example.org/bottom 0.1.0

replace example.org/bottom ../bottom
```

| Line                     | What it says                                                       |
| ------------------------ | ------------------------------------------------------------------ |
| `package PATH`           | the path of this package: where git finds it, without `https://`   |
| `cute VERSION`           | the oldest cute it is for                                          |
| `require PATH VERSION`   | a package it imports from, at this version or a newer one          |
| `replace PATH DIRECTORY` | takes that package from a directory, to work on both at once       |

`package` and `cute` have to be there, once each. From `--` on, a line is
a remark. Only the `replace` lines of the package you are in count, not
those of the packages it requires.

An older cute refuses the package, and says which one is wanted:

```
cute.mod: this package is for cute 0.3.0 or newer, and this is cute 0.2.0
```

## Fetching what a package requires

```sh
cute get                            # what cute.mod requires
cute get example.org/bottom         # require the newest version, and fetch it
cute get example.org/bottom@0.1.0   # require this version, and fetch it
```

Packages are fetched with git, which has to be installed. Version `0.1.0`
of a package is its tag `v0.1.0`. When two packages require different
versions of a third, all get the newer of the two. `check` fetches
nothing: it says what is missing.

`cute get` writes `cute.sum`, which records what was in each version.
Keep it in git beside `cute.mod`. A version whose tag was moved since is
refused.

What is fetched is kept in `~/.cache/cute/mod`, or where `CUTE_MODCACHE`
says, and is never fetched again. The server is asked for one version
at a time, without its history, and for nothing when all is there. A job
that starts on an empty machine, as in GitHub Actions, fetches it all
each time, so let it keep that directory:

```yaml
- uses: actions/cache@v4
  with:
    path: ~/.cache/cute/mod
    key: cute-${{ hashFiles('cute.sum') }}
    restore-keys: cute-
```
