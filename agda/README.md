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
| `Cubes/` | Types and terms over cubes: terms that depend on nothing but places are computable, and stay so when places are replaced |
| `Valued/` | The terms of `Terms/` with their values, the operations of each type, and the long rules as equations |
| `Cubes.agda`, `Moving/` | The model that is made of these values |
| `Canonical.agda` | The results |
| `Terms/Univalence.agda` | The path between types that an equivalence gives, and a proof that carrying along it is applying the equivalence |
| `Terms/Arithmetic.agda` | What cute computes directly on numerals is what the functions give |
| `Built.agda` | How a type that depends on nothing but places is built, and that such types have equal parts if they are equal |
| `Fragment/` | A smaller language with only the rules that the proofs about the kernel need, its own induction principle and model, and a translation into the language of `Syntax/` |
| `Kernel/` | The kernel's own code, translated by `Kernel/translate.py`, proofs that its points, faces and levels are right, and proofs about a part of the rest |
| `Joined.agda` | Terms with two ways to be rewritten have equal results |
| `Examples.agda` | Numbers that the proof computes, and elements that are composed and carried |
| `site/` | The proof as a book for the browser: a chapter for each large module, and the source of every module |
| `check-names.py` | A check that nothing in the two languages is missing from their models |
| `check-copies.py` | A check that what is written twice is the same |

Only `Equality.agda`, `Induction.agda`, the files in `Syntax/`, the files with the same names in `Fragment/` and `Fragment/Induction.agda` contain
postulates.

A file should import only the parts of `Syntax/` that it uses. Agda tries every rewrite rule that is imported each time it
computes, so importing the whole language makes checking many times slower.

Check everything with `agda -j7 --build-library`, where the number says how many files are checked at
once. With `-j9` on 14 cores, next to other work, a build from scratch took 35 minutes.

Then run `python3 check-names.py`. Agda does not notice when an equality is added to `Syntax/` and forgotten in
`Model/`, and the results would then say nothing about that equality. The script compares the names in both, and does the same
for the smaller language in `Fragment/`. It also checks that the induction principles follow every type and term, and reports
postulates in any other file. It does not compare what the equalities state.

`python3 check-copies.py` checks that the rules in `Fragment/` for contexts, places, paths and universes are the same
text as in `Syntax/`, and that the relation in `Kernel/WholeMeanings.agda` is the same text as in
`Kernel/Meanings.agda`.

`python3 Kernel/translate.py` writes `Interval.agda`, `Level.agda`, `Syntax.agda`, `Value.agda`, `Equivalence.agda`,
`Eval.agda`, `Conversion.agda` and `Check.agda` in `Kernel/` from the files of the same names in `src/cute/kernel`. Run it
after one of them changes. With `--check` it only says whether they still agree. `Kernel/heff.py` reads heff, and
`Kernel/running.py` translates the parts that may abort or run forever.

## Reading it in a browser

`python3 site/build.py DIRECTORY` writes the proof as a book, with a chapter for each large module and a page for each module.
Each name links to its definition. It takes a few seconds once everything is checked. Start at `index.html`. To see what a name
stands for by pointing at it, serve the directory, for example with `python3 -m http.server -d DIRECTORY`.

## How the long rules are covered

The rules that compute transport and composition in each kind of type are long, and they are not fields of `Model`. They
are proved in `Valued/`, each as an equation between whole terms with their values in the cube model: `transp-Π` is
proved as `transp-Πᵛ`, and so on. The equations are in `FunctionRules`, `PairRules`, `PathRules`, `RaisedRules`,
`SmallRules`, `SumRules` and `GluedRules`. `check-names.py` checks that each of these rules has an equation with its
name. It does not compare what the two state.

So `Induction.agda` is justified for the cube model, which is what the results are about, and for the small model in
`Decided.agda`, where all terms have the same value. Another model would have to satisfy the long rules as well, and
nothing here would ask for that.

## The smaller language

When the kernel applies a function, it takes the parts of the type that it computed for the function, and not those that the
function was defined with. So a proof about it needs that equal types of functions have equal parts, also in a context with
variables. For the language of `Syntax/` this is not proved. The cube model does not help, because it gives a type a value only
when all variables have one. `Built.agda` proves it for types that depend on nothing but places.

`Fragment/` has a smaller language, for which it is proved in every context. It has contexts, places, functions, pairs,
paths and universes. The rules for contexts, places, paths and universes are those of `Syntax/`, word for word. In the
rules for functions and pairs, the two parts of a type can be in different universes, and the type is in the larger one.
It has no faces, no transport, no composition and no glued types, and no sums, numbers, empty type or unit type. The
proofs in `Kernel/` are about this language. In the end `Kernel/Whole.agda` translates what they say into the language
of `Syntax/`, so the theorem about definitions is about the whole language.

**The smaller language has postulates of its own:** its rules, and its induction principle in `Fragment/Induction.agda`. This is
why they can be trusted:

- The induction principle follows a term, and has one case for each way to make a type or a term.
- It has no exceptions like the long rules above. Every rule of the smaller language is a field of the model record in
  `Fragment/Model/`, so the principle is justified for every model. `check-names.py` checks this.
- There are two models, and neither uses any postulate except those of the languages and of `Equality.agda`. In
  `Fragment/Shapes.agda` and the files next to it, a type says how it is built, and `Fragment/EqualParts.agda` reads off that
  equal types have equal parts, that no universe is a type of functions, and that the start is never the finish. So the rules
  do not make everything equal. `Fragment/Translation.agda` is the translation: every rule of the smaller language holds in `Syntax/`.

At first, the theorems in `Kernel/` assumed equal parts in all contexts of `Syntax/`. That was contradictory: on a face that
never holds, all types of one size are equal, also a universe and a type of functions.

These files have the postulates that `Kernel/Admitted.agda` depends on: `Equality.agda`, `Fragment/Induction.agda`, and
`Contexts.agda`, `Places.agda`, `Functions.agda`, `Pairs.agda`, `Paths.agda` and `Universes.agda` in `Fragment/` and in `Syntax/`.
It uses neither the cube model nor `Induction.agda`.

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
their parts. So every transport that the kernel accepts satisfies the premise. This comes from reading the kernel and is
not proved in Agda, where equal types of functions are only proved to have equal parts in the smaller language of `Fragment/`. Where only the whole type is known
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

- It is about functions, pairs, paths, universes, points of the interval, `let` and definitions.
- The whole kernel is translated, but nothing is proved about these parts: transport, composition, glued types, data types
  with their constructors and eliminations, numerals, operations that are computed on numerals directly, postulates that are
  added, metavariables and holes.
- The two parts of a type of functions or pairs can be in different universes, as in `(A : U) -> A -> A`. The language of
  `Syntax/` has them only in one universe, so such a type stands for one whose parts are moved to the larger universe with
  `Up`. `Terms/TwoUniverses.agda` defines it, and proves that it is the type of `Syntax/` where both universes are the same.

The last chapter of the book says what the theorems state and what is left for each part of the kernel.

Inductive types in general are not part of the language here: types with parameters, indices, recursive arguments and paths.
Numbers, sums, the empty type and the unit type are the only ones. So nothing here says anything about the others.

The functions in `Terms/Arithmetic.agda` are written after the kernel by hand. Nothing checks that they are the same as the
code in `src/cute/kernel`.
