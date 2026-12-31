# The core language, up to equality

`Syntax.agda` describes the core language with functions, paths, natural numbers and all universes. Equal terms are the
same term there, and substitution computes by rewriting. `Canonical.agda` proves that every closed number is equal to a
numeral, that no closed term is an element of every type, and that zero is not one. The first two also hold for terms
that depend on places. This is why a path between numbers has equal ends, and why there is no path from zero to one.

A face is where a place is at the finish, as in cute itself. A term can be given on two faces that cover everything, if
both agree where they meet. A number given only at the two ends of a line extends to the whole line only if the ends are
equal.

| File | Content |
| --- | --- |
| `Equality.agda` | Equality as a proposition, along which values can be carried |
| `Syntax.agda` | The language |
| `Model.agda`, `Model/` | What has to be given to prove something about the whole language |
| `Induction.agda` | A model holds for the whole language |
| `Decided.agda` | A small model that decides which of two faces covers everything, if they do together |
| `Cubes.agda`, `Cubes/` | The model that says that terms that depend on nothing but places are computable, and stay so when places are replaced |
| `Canonical.agda` | The results |
| `Joined.agda` | Terms with two ways to be rewritten have equal results |
| `Examples.agda` | Numbers that the proof computes |
| `check-names.py` | A check that nothing in the language is missing from the model |

Only `Equality.agda`, `Syntax.agda` and `Induction.agda` contain postulates.

Check everything with `agda --build-library`, or `agda Canonical.agda`. This takes about six minutes the first time.

Then run `python3 check-names.py`. Agda does not notice when an equality is added to `Syntax.agda` and forgotten in
`Model/`, and the results would then say nothing about that equality. The script compares the names in both, and reports
postulates in any other file. It does not compare what the equalities state.
