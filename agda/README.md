# The core language, up to equality

`Syntax/` describes the core language with functions, pairs, sums, paths, the empty type, the unit type, natural
numbers, all universes and glued types, with transport and composition in every type. Equal terms are the same term
there, and substitution computes by rewriting. `Canonical.agda` proves that every closed number is equal to a numeral,
that no closed term is an element of every type, and that zero is not one. The first two also hold for terms that depend
on places. This is why a path between numbers has equal ends, and why there is no path from zero to one.

Every closed element of a sum comes from one of its two types, the empty type has no closed element, and the unit type
has only one. These results also hold for terms that depend on places.

A face is where a place is at the finish, as in cute itself. A term can be given on two faces that cover everything, if
both agree where they meet.

`transp` carries an element along a line of types, and `comp` composes sides that are given on a face with a base. Both
are part of the language and work in every type, also in one that is a variable or an element of a universe. So the
results above hold for closed terms with any transport and composition in them. Each kind of type has a rule that says
what the two do there. These are the rules of cute's kernel, apart from the differences listed below.

A glued type is a type that is given on a face, together with a type below and a map between them. The map either
belongs to an equivalence, or carries elements back along the sides of a composition of types. `Glue` is the first kind,
and a composition in a universe is the second.

| File | Content |
| --- | --- |
| `Equality.agda` | Equality as a proposition, along which values can be carried |
| `Syntax.agda`, `Syntax/` | The language, with one file for each kind of type, and the rules for transport and composition |
| `Terms/` | Terms that the long rules are written with |
| `Model.agda`, `Model/` | What has to be given to prove something about the whole language |
| `Induction.agda` | A model holds for the whole language |
| `Assignments.agda`, `Covered.agda` | Places put at the start or the finish, and what is equal on a face |
| `Decided.agda` | A small model that decides which of two faces covers everything, if they do together |
| `Cubes/` | Types and terms over cubes: what it means that a term is computable, and that it stays so when places are replaced. The cubes may contain variables, and then values may be unknown |
| `Valued/` | The terms of `Terms/` with their values, the operations of each type, and the long rules as equations |
| `Cubes.agda`, `Moving/` | The model that is made of these values |
| `Canonical.agda` | The results |
| `Terms/Univalence.agda` | The path between types that an equivalence gives, and a proof that carrying along it is applying the equivalence |
| `Terms/Arithmetic.agda` | What cute computes directly on numerals is what the functions give |
| `Built.agda`, `Built/` | How a type is built, and that equal types have equal parts in every context without faces |
| `Kernel/` | The kernel's own code, translated by `Kernel/translate.py`, proofs that its points, faces and levels are right, and proofs about a part of the rest |
| `Joined.agda` | Terms with two ways to be rewritten have equal results |
| `Examples.agda` | Numbers that the proof computes, and elements that are composed and carried |
| `site/` | The proof as a book for the browser: a chapter for each large module, and the source of every module |
| `check-names.py` | A check that nothing in the language is missing from the model |

Only `Equality.agda`, `Induction.agda` and the files in `Syntax/` contain postulates.

A file should import only the parts of `Syntax/` that it uses. Agda tries every rewrite rule that is imported each time it
computes, so importing the whole language makes checking many times slower.

Check everything with `agda -j7 --build-library`, where the number says how many files are checked at
once. With `-j9` on 14 cores, next to other work, a build from scratch took 35 minutes.

Then run `python3 check-names.py`. Agda does not notice when an equality is added to `Syntax/` and forgotten in
`Model/`, and the results would then say nothing about that equality. The script compares the names in both. It also checks that the
induction principle follows every type and term, and reports postulates in any other file. It does not compare what the equalities state.

`python3 Kernel/translate.py` writes `Interval.agda`, `Level.agda`, `Syntax.agda`, `Value.agda`, `Equivalence.agda`,
`Eval.agda`, `Conversion.agda` and `Check.agda` in `Kernel/` from the files of the same names in `src/cute/kernel`. Run it
after one of them changes. With `--check` it only says whether they still agree. `Kernel/heff.py` reads heff, and
`Kernel/running.py` translates the parts that may abort or run forever. It leaves out why a term was refused, which the kernel
itself never uses.

## Reading it in a browser

`python3 site/build.py DIRECTORY` writes the proof as a book, with a chapter for each large module and a page for each module.
Each name links to its definition. It takes a few seconds once everything is checked. Start at `index.html`. To see what a name
stands for by pointing at it, serve the directory, for example with `python3 -m http.server -d DIRECTORY`.

## How the long rules are covered

The rules that compute transport and composition in each kind of type are long, and they are not fields of `Model`. They
are proved in `Valued/`, each as an equation between whole terms with their values in the cube model: `transp-Π` is
proved as `transp-Πᵛ`, and so on. The equations are in `FunctionRules`, `PairRules`, `PathRules`, `RaisedRules`, `MarkedRules`,
`SmallRules`, `SumRules` and `GluedRules`. `check-names.py` checks that each of these rules has an equation with its
name. It does not compare what the two state.

So `Induction.agda` is justified for the cube model, which is what the results are about, and for the small model in
`Decided.agda`, where all terms have the same value. Another model would have to satisfy the long rules as well, and
nothing here would ask for that.

## Equal parts

When the kernel applies a function, it takes the parts of the type that it computed for the function, and not those that the
function was defined with. So a proof about it needs that equal types of functions have equal parts, also in a context with
variables. `Built/EqualParts.agda` proves this for the language of `Syntax/`, in every context without faces. It reads it off
from the cube model, in which every type says how it is built.

There the two parts of a type are in the same universe, and the kernel allows different ones. So both parts are moved to the larger
universe, and each is marked with the universe that it came from. `Marked n A` is a type of the language with the same elements as
`A`. Without the marks, a type that is moved from a smaller universe could not be told from one that was `Up A` from the start.
`Terms/EqualParts.agda` proves that equal types of this kind have equal parts in the same universes.

Some rules ask that something holds only on a face. A face says which variables are at the start and which are at the
finish. `Terms/SolvedFaces.agda` replaces them by these ends, which gives a context without faces again, and proves that what
holds there holds on the face. `Kernel/SolvedFaces.agda` does this for the faces of the kernel, and gives the world where such
a face holds. It needs that a point of the kernel mentions only variables that stand for a place, which
`Kernel/Mentioned.agda` proves for every operation on points. When the kernel checks a transport, it compares the line of types
with its start on each face where nothing is carried. `Kernel/LinesOnSolutions.agda` proves that the line then stays the same
on all of them, as the rule for transport asks.

Nothing is proved about composition in the kernel yet. Three files have what it needs. `Terms/Sides.agda` makes one side on a
union of faces out of sides that agree. `Kernel/WorldsOnFaces.agda` has the world where a side is given, and says how it is seen
from the world where the face is solved, and back. `Kernel/TermsMove.agda` proves that what was checked in one of them holds
in the other.

Functions and pairs whose parts are in two universes are carried along a line by the same rules as those of `Syntax/`.
`Terms/CarriedFunctionsApplied.agda` proves it for a function that is applied to an argument, and
`Terms/CarriedPairParts.agda` for a pair. In this form the rules say what the kernel computes.
These rules have a premise: where the whole type stays the same along the line, its parts do so too. The kernel never checks it.
`Kernel/PartsStay.agda` proves that it always holds, for types of functions, pairs and paths, in every world that the kernel can
be in. It solves each face where the type stays the same, and uses that equal types have equal parts.

At first, the theorems in `Kernel/` assumed equal parts in all contexts of `Syntax/`. That was contradictory: on a face that
never holds, all types of one size are equal, also a universe and a type of functions. Now `Fits-in` in
`Kernel/EvalCorrect.agda` asks for a context without faces.

`Kernel/Admitted.agda` depends on the postulates in `Equality.agda`, `Induction.agda` and `Syntax/`.

## Contexts with variables

The cube model is made for two cases, which differ in the parameter `Variables`. Without variables, every number has a
numeral. This gives the results about closed terms. With variables, the value of a number, or of an element of a sum, of the
unit type or of the empty type may be unknown. An unknown value comes with a region in which it is known, and with its values
there, because it can become known when places are replaced. Every type has an operation `complete`, which gives a value to
any term that is known in a region. So every variable has a value, and the model says how each type is built.

Contexts with faces are left out of this on purpose. On a face that never holds, all types of one size are equal, so equal types
have no equal parts there. A cube never contains a face, so the model never meets this case.

## Numerals, levels and definitions

cute computes addition, multiplication, subtraction, division, remainders and comparisons of numerals directly. It does so
only for functions that satisfy certain equations, which the kernel checks. `Terms/Arithmetic.agda` proves that such a
function gives the numeral that cute computes, and that the quotient and the remainder are those of division. A
numeral is a number that is written out with `su` and `ze`.

A definition in cute can have level variables. It stands for what it becomes when they are replaced by numbers, and
`Syntax/` describes the types and terms at each number. So the results hold for every such choice. `Kernel/LevelCorrect.agda`
follows the operations on levels in `src/cute/kernel/level.hf` and proves that they give the right number for every
choice, and that two levels that cute takes to be equal are then the same number.

A definition is equal to what it stands for, so a term with definitions is the term in which they are written out. The
language here has no names for definitions, and the results say nothing about a term that uses a postulate.

## Differences from the kernel

The rules `transp-Π`, `transp-Σ`, `transp-Path`, `transp-Up`, `transp-inl` and `transp-inr` have a premise that the
kernel does not have. Where the face is reached, the kernel asks that the type stays the same along the line. The rules
here ask this of the parts of the type too. In the kernel the second follows from the first: `convertRigid` in
`src/cute/kernel/conversion.hf` compares two types of functions, pairs or paths, or two uses of a data type, by comparing
their parts. `Kernel/PartsStay.agda` proves it for functions, pairs and paths, and in `Syntax/` itself, so it does not depend
on how the kernel compares types. For `Up` and sums it comes from reading the kernel. Where only the whole type is known
to stay the same, the rules here give no equation, so they state less than the kernel computes. The results about closed
terms still cover those terms, since the model gives every transport a value.

The rules follow the kernel later than 0.6.0. Up to 0.6.0, `transportGlue` in `src/cute/kernel/eval.hf` used two sides
that did not agree where the line stays the same and the face holds while the type below changes. This was found while
writing the rules here. It is fixed, with tests in `test/Soundness/Kan.ct`.

cute has types of functions and pairs whose two parts are in different universes, and glued types whose base is in a
smaller universe. In `Syntax/` all parts of a type are in the same universe, and a type is moved to the next one by `Up`. `Up A`
and `A` have the same elements up to `raise` and `lower`, but they are not equal types.

`always` is the face on which a place is at the finish along a whole line. The language has it as an operation with its
own equations.

## What is missing

The goal is a proof that the kernel is correct: if it accepts a term at a type, the term has that type by the rules. **This is
proved for a part of the language, and not for all of it.** `definition-right` in `Kernel/Admitted.agda` says: if the kernel admits a
definition, and its type and its term are covered, then the type stands for a type of `Syntax/` and the term stands for an
element of it. `covered` in `Kernel/Covered.agda` is a function that says yes or no, and looks only at the term.

- It is about functions, pairs, universes, points of the interval, `let` and definitions, and about one of these two: types of
  paths, or transport. A program that has both is not covered. The kernel carries a path along a line with composition, and a
  composition of types is a glued type. So transport and paths can only be covered together when those two are. Without types of
  paths there are few lines of types to carry something along, so this is a step on the way and not of much use by itself.
- The whole kernel is translated, but nothing is proved about these parts: composition, glued types, data types
  with their constructors and eliminations, numerals, operations that are computed on numerals directly, postulates that are
  added, metavariables and holes.
- The two parts of a type of functions or pairs can be in different universes, as in `(A : U) -> A -> A`. The language of
  `Syntax/` has them only in one universe, so such a type stands for one whose parts are moved to the larger universe with
  `Up`, and marked with the universe that they came from. `Terms/TwoUniverses.agda` defines it and proves its rules. A
  marked type has the same elements. Also where both universes are the same, the type is the one with marked parts.

The last chapter of the book says what the theorems state and what is left for each part of the kernel.

Inductive types in general are not part of the language here: types with parameters, indices, recursive arguments and paths.
Numbers, sums, the empty type and the unit type are the only ones. So nothing here says anything about the others.

The functions in `Terms/Arithmetic.agda` are written after the kernel by hand. Nothing checks that they are the same as the
code in `src/cute/kernel`.
