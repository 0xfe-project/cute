---
title: Modules and names
---

`open import Builtin.Nat` loads the file `Builtin/Nat.ct`. cute looks
for it in `lib/`, `examples/`, `test/` and `src/` of the current
[package](packages.md), and in `lib/` of each package it requires. It is
an error if two of these places contain the same module.

There are three ways to import a module:

- `import M` lets you use a definition `x` of `M` as `M.x`;
- `import M as N` lets you use it as `N.x`;
- `open import M` lets you use it as `x`.

After an `open import` you can choose which names it brings in:

- `using (a; b)` brings in only `a` and `b`;
- `hiding (a)` brings in everything except `a`;
- `renaming (a to b)` brings in `a` under the name `b`;
- `public` also passes the names on to every file that imports this one.

Every definition has a full name that includes its
module, such as `Builtin.Path.ap`. Two open modules can therefore define the
same name, and it is an error only if you use that name. There are more
examples in [`test/Programs/Modules.ct`](test/Programs/Modules.ct).

## Namespaces

`namespace N where` puts definitions in the namespace `N`. You can open it
in three ways:

- `open N` applies to the rest of the file;
- `open N in e` applies only to `e`;
- `<= open N` applies to the clauses below it.

A data type is a namespace that contains its constructors, such as `ℕ.zero`.
`namespace ℕ where` can add more definitions to it. Constructors can also be
written without the type, like other definitions of the module.

## What a name means

`N.x` always means the `x` inside `N`. What `N` is follows the usual rule
for names, so the nearest meaning counts: an argument called `N` hides a
module called `N`. If `N` is a module, a namespace or a record type, `x`
is a name declared there. If `N` is an element of a record type, `x` is one
of its [fields](records.md).

Where an element of a data type is expected, a name that is not defined in
scope is looked up in the namespace of that type. If `favourite` is defined in
`namespace Colour`, then `chosen : Colour` can be defined by
`chosen => favourite`. If two types have a constructor `red`, the expected type
decides which one is meant. There are examples in
[`test/Programs/NamesByType.ct`](test/Programs/NamesByType.ct).
