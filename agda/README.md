# The core language, up to equality

`Syntax.agda` describes the core language with functions, paths, natural numbers and all universes. Equal terms are the
same term there, and substitution computes by rewriting. `Canonical.agda` proves that every closed number is equal to a
numeral, that no closed term is an element of every type, and that zero is not one. The first two also hold for terms
that depend on places. This is why a path between numbers has equal ends, and why there is no path from zero to one.

| File | Content |
| --- | --- |
| `Equality.agda` | Equality as a proposition, along which values can be carried |
| `Syntax.agda` | The language |
| `Model.agda`, `Model/` | What has to be given to prove something about the whole language |
| `Induction.agda` | A model holds for the whole language |
| `Cubes.agda`, `Cubes/` | The model that says that terms that depend on nothing but places are computable, and stay so when places are replaced |
| `Canonical.agda` | The results |
| `Joined.agda` | Terms with two ways to be rewritten have equal results |
| `Examples.agda` | Numbers that the proof computes |

Only `Equality.agda`, `Syntax.agda` and `Induction.agda` contain postulates.

Check everything with `agda --build-library`, or `agda Canonical.agda`. This takes about five minutes the first time.
