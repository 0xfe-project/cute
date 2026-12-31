# The core language, up to equality

`Syntax/` describes the core language with functions, pairs, sums, paths, the empty type, the unit type, natural
numbers and all universes. Equal terms are the
same term there, and substitution computes by rewriting. `Canonical.agda` proves that every closed number is equal to a
numeral, that no closed term is an element of every type, and that zero is not one. The first two also hold for terms
that depend on places. This is why a path between numbers has equal ends, and why there is no path from zero to one.

Every closed element of a sum comes from one of its two types, the empty type has no closed element, and the unit type
has only one. These results also hold for terms that depend on places.

A face is where a place is at the finish, as in cute itself. A term can be given on two faces that cover everything, if
both agree where they meet. A number given only at the two ends of a line extends to the whole line only if the ends are
equal.

Sides are lines that are given on a face and start at a base. Numbers with such sides can be composed: `hcomp` gives a
number that is where the sides finish, wherever the face is reached. This is part of the language, so every result above
holds for numbers with compositions too. `Composition.agda` says what it means that a type has compositions, and shows
it for numbers. A type of functions, pairs or paths has compositions if the types it is made of have them. For pairs, elements of the
second type must also be carried along lines. They are defined at every argument, for both parts and at every place, by the same rules that cute uses. Compositions of types, and compositions in a type
that is only a variable, are not covered. Compositions in sums, in the empty type and in the unit type are missing too.

An element of a type can be carried along a line on which the variables of the type change. `Transport.agda` says what
it means that this works for a type. There is a face on which the line does not change, and the element stays the same
where that face is reached. A face can consist of several parts, and the line has to be constant on each part, as in
cute. "Constant" means here that the variables stay the same along the line. cute asks for less: only the type has to
stay the same.

Carrying is defined from the structure of the type, so the language and the model need nothing new for it. Numbers, the unit type,
the empty type and universes do not depend on variables, so nothing happens to their elements. Types only change along a line because the
ends of a path type do, and this reaches the types of functions and pairs that are made of such paths. Elements of a type
that is only a variable, or that is given by an element of a universe that changes, cannot be carried yet. The same goes for elements of a
sum: cute has a rule of its own for them, and it does not follow from case analysis, because a sum whose side is not
known has to stay the same where the face is reached.

| File | Content |
| --- | --- |
| `Equality.agda` | Equality as a proposition, along which values can be carried |
| `Syntax.agda`, `Syntax/` | The language, with one file for each kind of type |
| `Model.agda`, `Model/` | What has to be given to prove something about the whole language |
| `Induction.agda` | A model holds for the whole language |
| `Faces.agda` | Terms that are given on faces |
| `Composition.agda`, `Composition/` | Compositions of numbers, functions, pairs, paths and raised types |
| `Transport.agda`, `Transport/` | Elements carried along lines of types, and compositions along such lines |
| `Covered.agda` | Numbers on a face are equal if they are equal wherever places are put so that the face is reached |
| `Decided.agda` | A small model that decides which of two faces covers everything, if they do together |
| `Cubes.agda`, `Cubes/` | The model that says that terms that depend on nothing but places are computable, and stay so when places are replaced |
| `Numerals.agda` | Numbers that are written out |
| `Canonical.agda` | The results |
| `Joined.agda` | Terms with two ways to be rewritten have equal results |
| `Examples.agda` | Numbers that the proof computes, and paths that are composed and carried |
| `check-names.py` | A check that nothing in the language is missing from the model |

Only `Equality.agda`, `Induction.agda` and the files in `Syntax/` contain postulates.

A file should import only the parts of `Syntax/` that it uses. Agda tries every rewrite rule that is imported each time it
computes, so importing the whole language makes checking many times slower.

Check everything with `agda --build-library`, or `agda Canonical.agda`. This takes a few minutes the first time.

Then run `python3 check-names.py`. Agda does not notice when an equality is added to `Syntax/` and forgotten in
`Model/`, and the results would then say nothing about that equality. The script compares the names in both, and reports
postulates in any other file. It does not compare what the equalities state.

## What is missing

These parts of cute's kernel are not covered, so nothing here says anything about them:

- transport and composition in a type that is only a variable or an element of a universe
- composition of types, which gives a type of its own
- Glue, and with it that univalence computes
- transport and composition in sums, and composition in the empty type and the unit type
- inductive types in general, with parameters, indices, recursive arguments and paths; numbers, sums, the empty type and
  the unit type are the only ones here
- numerals and arithmetic that the kernel computes directly, level variables, and definitions
