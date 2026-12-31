# The core language, up to equality

`Syntax.agda` describes the core language with functions, pairs, paths, natural numbers and all universes. Equal terms are the
same term there, and substitution computes by rewriting. `Canonical.agda` proves that every closed number is equal to a
numeral, that no closed term is an element of every type, and that zero is not one. The first two also hold for terms
that depend on places. This is why a path between numbers has equal ends, and why there is no path from zero to one.

A face is where a place is at the finish, as in cute itself. A term can be given on two faces that cover everything, if
both agree where they meet. A number given only at the two ends of a line extends to the whole line only if the ends are
equal.

Sides are lines that are given on a face and start at a base. Numbers with such sides can be composed: `hcomp` gives a
number that is where the sides finish, wherever the face is reached. This is part of the language, so every result above
holds for numbers with compositions too. `Composition.agda` says what it means that a type has compositions, and shows
it for numbers. A type of functions, pairs or paths has compositions if the types it is made of have them. For pairs, elements of the
second type must also be carried along lines. They are defined at every argument, for both parts and at every place, by the same rules that cute uses. Compositions of types, and compositions in a type
that is only a variable, are not covered.

An element of a type can be carried along a line on which the variables of the type change. `Transport.agda` says what
it means that this works for a type. There is a face on which the line does not change, and the element stays the same
where that face is reached. A face can consist of several parts, and the line has to be constant on each part, as in
cute. "Constant" means here that the variables stay the same along the line. cute asks for less: only the type has to
stay the same.

Carrying is defined from the structure of the type, so the language and the model need nothing new for it. Numbers and
universes do not depend on variables, so nothing happens to their elements. Types only change along a line because the
ends of a path type do, and this reaches the types of functions and pairs that are made of such paths. Elements of a type
that is only a variable, or that is given by an element of a universe that changes, cannot be carried yet.

| File | Content |
| --- | --- |
| `Equality.agda` | Equality as a proposition, along which values can be carried |
| `Syntax.agda` | The language |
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

Only `Equality.agda`, `Syntax.agda` and `Induction.agda` contain postulates.

Check everything with `agda --build-library`, or `agda Canonical.agda`. This takes about fifteen minutes the first time.

Then run `python3 check-names.py`. Agda does not notice when an equality is added to `Syntax.agda` and forgotten in
`Model/`, and the results would then say nothing about that equality. The script compares the names in both, and reports
postulates in any other file. It does not compare what the equalities state.
