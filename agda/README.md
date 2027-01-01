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
| `WithoutTypes.agda` | A model that forgets all types. It shows that the start is not the finish in a context without faces |
| `Kernel/` | The kernel's own code, translated by `Kernel/translate.py`, proofs that its points, faces and levels are right, and proofs about a part of the rest that need an assumption |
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
`Model/`, and the results would then say nothing about that equality. The script compares the names in both, and reports
postulates in any other file. It does not compare what the equalities state.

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
not proved in Agda, where equal types of functions are only assumed to have equal parts, and only in `Kernel/`. Where only the whole type is known
to stay the same, the rules here give no equation, so they state less than the kernel computes. The results about closed
terms still cover those terms, since the model gives every transport a value.

The rules follow the kernel later than 0.6.0. Up to 0.6.0, `transportGlue` in `src/cute/kernel/eval.hf` used two sides
that did not agree where the line stays the same and the face holds while the type below changes. This was found while
writing the rules here. It is fixed, with tests in `test/Soundness/Kan.ct`.

cute has types of functions and pairs whose two parts are in different universes, and glued types whose base is in a
smaller universe. Here all parts of a type are in the same universe, and a type is moved to the next one by `Up`. `Up A`
and `A` have the same elements up to `raise` and `lower`, but they are not equal types.

`always` is the face on which a place is at the finish along a whole line. The language has it as an operation with its
own equations.

## What is missing

**The theorems about evaluation, conversion, checking and definitions in `Kernel/` are conditional.** They assume
`∀ {Γ} → No-face Γ → Equal-parts-in Γ`: in every context without faces, equal types of functions, pairs or paths have equal
parts, and no universe is such a type unless the start is the finish there. `Equal-parts-in` is in `Kernel/Parts.agda`.

- For contexts that contain only places, `Kernel/PartsThere.agda` proves it, and also for contexts where the start is the
  finish. **For contexts with variables it is open**, and the kernel reaches such a context as soon as it goes under the binder of a
  function.
- In a context without faces, the start is not the finish. `WithoutTypes.agda` proves this. So the assumption says that no
  universe is a type of functions there.
- For all contexts the corresponding assumption is false: on a face that never holds, all types of one size are equal, also a
  universe and a type of functions. `Kernel/Contradiction.agda` proves that it is contradictory. The theorems used it at first.

In the files, the assumption speaks about the contexts that are `Reached`. They have no faces, and a switch says whether they may
have variables. Without variables there is nothing left to assume, but then no type of functions or pairs is covered.
`Kernel/Admitted.agda` states both cases and applies them to definitions: three that need the assumption, such as the function that
gives back its argument, and two that do not, which are about a path between types.

The goal is a proof that the kernel is correct: if it accepts a term at a type, the term has that type by the rules. This is
not proved. There are proofs for a part of the language, and they need the assumption above:

- They are about functions, pairs, paths, universes, points of the interval, `let` and definitions.
- The whole kernel is translated, but nothing is proved about these parts: transport, composition, glued types, data types
  with their constructors and eliminations, numerals, operations that are computed on numerals directly, postulates that are
  added, metavariables and holes.
- A type of functions or pairs whose two parts are in different universes is not covered either. Many definitions have such
  a type: in `(A : U) -> A -> A`, the first part is in a larger universe than the second.
- `check-right` in `Kernel/CheckCorrect.agda` says that a term that the kernel accepts has the type, or that one of its
  parts is not covered. `Beyond` lists what this can be.

The last chapter of the book says what the theorems state and what is left for each part of the kernel.

Inductive types in general are not part of the language here: types with parameters, indices, recursive arguments and paths.
Numbers, sums, the empty type and the unit type are the only ones. So nothing here says anything about the others.

The functions in `Terms/Arithmetic.agda` are written after the kernel by hand. Nothing checks that they are the same as the
code in `src/cute/kernel`.
