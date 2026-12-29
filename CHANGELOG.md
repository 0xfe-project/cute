# Changelog

## Unreleased

- `cute check` and `cute doc` read Markdown: the examples in it are
  checked, and shown with links, types and drawings.
- The pages of `cute doc` show the type of constructors that are operators,
  as `∷`, of the operator and the `◌` in `(x ·◌)`, and of the names in the
  type of an argument of a `λ`. `- a` is no longer shown as subtraction.
- cute reads its files by a parser written and checked in cute itself, with
  the library `Cute.Parsing`. All
  lines that cannot be read are reported at once, not only the first, and a
  bracket never closed costs its definition, not the file.
- In `Cute.Parsing`, a circle within another may begin with the outer one.
  What stands behind a circle may begin with a circle, as in `many (the i)`,
  and is judged when both are closed.
  A text that ends more than 1000 circles deep is told as a mistake.
  `fill` refuses a hole that is called like a circle in the rule it stands in,
  and a token refuses a hole that is not closed in it.
- `Cute.Parsing.Described` has grammars as data and says what each
  describes, and `Cute.Parsing.Unambiguous` proves of every one, circles
  included, that it reads no tokens in two ways if the check of
  `Cute.Parsing` finds nothing wrong with it.
- `#extract NAMES as MODULE to "FILE"` writes functions, and all they
  call, as a module of heff. It starts with a stamp of the cute that wrote
  it, and `cute check --kept` fails when it is not up to date.
- `<= elim e` changes the goal and the arguments to what `e` came to, also
  when `e` is no variable, and `<= elim e in p` names the equation.
- Only a rule tells cases apart. Clauses such as `f zero => …` need
  `f n <= elim n` above them, and the message says what to write. A pair,
  `⋆` and a type with a single constructor are still taken apart anywhere.
- `<= elim m n` takes several apart in turn, with one row of clauses. Each is
  an argument, so what is computed stands in brackets: `<= elim (f n)`, where
  it was `<= elim f n`.
- The element of `Unit` is `⋆`, no longer `star`.
- `<= split` builds a pair by clauses for `.1` and `.2`, which may take more
  arguments.
- Clauses answer with `=>`, no longer `=`. Those under a rule say all the
  arguments, and after a `|` what was taken apart that is none of them.
- `cute serve` says where each hole, problem and note ends, not only
  where it starts.
- Adding and subtracting in ℤ no longer counts down, in cute and in the heff
  written from it. `m ∸ 0` is `m` by computing.
- `cute serve` answers `(refine HOLE "elim n")`: what a rule leaves to
  prove, a hole for each clause.
- `cute serve` checks again only the definitions that changed, and those
  that rest on them.
- `cute serve` answers `(at "FILE" ROW COLUMN)` for any term: its type, what is
  in scope there and what brought it in, and which definition or constructor a
  name means.
- `cute serve` reads requests by a grammar written in cute, as it reads files,
  and says what is wanted where one is wrong.
- `tokens-after` in `Cute.Parsing` goes on with a token that was not finished
  where an earlier text ended.
- The pages of `cute doc` tell constructors of one name apart, such as `and`
  of a test and `and` of a claim: each links to its own type.
- `λ i → ?hole` where a path is wanted leaves a hole, and is no longer
  called wrong.
- `match e of` and `box j of` are gone. What they did in an expression, a
  definition after `where` does, by clauses or by `<= box`. Messages show
  `elim e | c => …` and `hcomp {A} (λ j → [ … ]) floor` for them.
- What is not found yet is numbered from 1 in each message: `?1 ≡ ?1`.
- `<= lemma a` shows the goal by a lemma. What it still asks for is shown
  below, by clauses named after its parameters, `.name x => …`.
- `<= two-steps n` takes `n` apart by an eliminator of one's own, whose result
  is `P n`. `P` is found from the goal, as for `elim`, and `in p` names the
  equation. A clause has the pattern of its case, and after `|` what the case
  is given besides, `(suc (suc m)) | h => …`, or its name, `.further n m h`.
- `record Monoid ℓ : Type (ℓ + 1) where` names the fields of a type.
  `M .unit` takes one, and `<= split` builds a record by a clause for each.
  `#extract` writes heff's record types for them.
- `include Monoid ℓ as monoid` in a record takes the fields of another in, so
  that one `<= split` builds both, and `G .monoid` is what they make.
  `Monoid ℓ with [ .Element => A ]` is the type of those with a field fixed.
- `Group`, `AbelianGroup`, `Ring` and `CommutativeRing` of `Cute.Algebra` are
  built by one `<= split`, and `G .unit` takes a field directly. The operations
  of a ring are in the namespace `Arithmetic`, no longer in `Ring`.
- `<= elim e` on a pair computes `e` once, not once for each part.
- `<= intro` works below a clause with `|`: `x | zero => …`.
- `#extract` writes a recursive definition after `where` as a function of
  its own. What it wrote before was not accepted by heff.
- `Monoid`, `Group`, `AbelianGroup`, `Ring`, `CommutativeRing` and
  `Subgroup` are records: `G .monoid` instead of `G.1`.
- `[ a , b , c ]` and `[ ]` write lists, and other types with `nil` and
  `◌∷◌`, in expressions and patterns. Messages and results show them so.
- What stands after `where` is a definition: it has a type, may take
  arguments, is written by clauses, and may call itself. `where x = e` is
  gone. It may stand below the clauses of any rule, for all of them.
- `xs !old i` in the contract of a method, or in an invariant, is what the
  array held when the method started.
- A loop of a method may leave out `decreases`, and then need not end. The
  C of such a method says `terminates \false`.
- `tactic f : List Given → Tactic` makes a tactic of a function in cute. It
  asks about the goal and what is in scope, and gives a proof as data. See
  `Cute.Tactic`, and `Cute.Tactic.Assumption` for a small one.
- A tactic may stand after `<=`, and what it leaves to show is shown by the
  clauses below it. `ext`, in `Cute.Tactic.Ext`, shows an equation of
  functions, pairs, records or equivalences by their parts. A tactic can ask
  for the `fields-of` a record.
- Where a lemma after `<=` leaves only one thing to show, its clauses may go
  without the name.
- `linear` is a tactic written in cute, and no longer a keyword: import
  `Cute.Tactic.Linear` where it is used. It says when it leaves out numbers
  of 300 digits or more.
- A verified method can call another one, by `call` and `callable`, and is
  proved from the contract of what it calls.
- `cute check` says which postulates each file rests on, by name, file and
  line, and `cute serve` answers `(rests "FILE" "NAME")` for one definition.
- `append-empty`: a vector followed by nothing is itself.
- `Cute.Algebra`: monoids, groups, abelian groups, rings and commutative
  rings, with their basic laws. Among them are ℕ, ℤ, lists as the free
  monoid, the loops of a space and the ways to exchange the elements of a
  set. Isomorphic monoids and isomorphic groups are equal.
  Subgroups, kernels and images, quotients by a normal subgroup, and the
  first isomorphism theorem. Free groups, Cayley's theorem, the integers
  modulo a number, and the fundamental group of the circle as ℤ.
- `Cute.HITs.Quotient`: the quotient of a type by a relation, as a set.
- `Cute.Theorem.HomotopyGroup`: the homotopy groups of a space, which commute
  from dimension two on, what a function does to them, and the suspension
  from each dimension to the next.
- `linear` is quick also where a fact is taken many times, as
  for divisions inside each other.
- `<= elim e`, where `e` is no variable, no longer unfolds the whole goal to
  find `e` in it, so it is quick also beside what unfolds to something large.
- Two uses of one definition are compared by their arguments before they
  are unfolded, so large proofs are checked much faster.
- `cute check --times` says which definitions took long.
- `#normal` and `#write` stop at a definition that did not go through, and
  say which, instead of printing all that waits for it.
- Long chains of operators are read quickly. The time for `a + a + a …`
  doubled with each `+`.
- An argument inferred by computing a type keeps its level, and one read off
  the goal no longer ends `cute` with `out of scope`.
- A level that nothing settles is an error where it was left out. It was
  taken to be 0.
- `String` and `Rune` are types of their own. A string is bytes, as in heff,
  and no longer a list of numbers; `'a'` is a rune, and strings have the
  escapes `\r`, `\xNN` and `\u{…}`. `Cute.Data.String` takes the place of
  `Cute.Data.Text`, and `#write` wants a `String`. `#extract` writes them
  as the `String` and `Rune` of heff.
- `Pointed ℓ`, `Pointed (ℓ + 1)` and `Pointed 0` give a definition its
  levels, in place of `(Pointed : Type (ℓ + 1))`. Messages show the levels
  where two types look the same without them.

## 0.1.0

The first release: a proof assistant for cubical type theory, with its
library.

### The language

- Paths, `transp`, boxes and `Glue`, so univalence and function
  extensionality are proved and compute.
- Data types with paths among their constructors, indexed families, and
  functions by pattern matching with `where`.
- Universe levels, implicit arguments, namespaces, and operators placed
  by `order`.
- `linear` settles linear arithmetic over ℕ and ℤ, and the kernel checks
  the proof it finds.

### The library

- The loops of the circle are ℤ, the Hopf fibration, Eckmann–Hilton,
  Freudenthal's suspension theorem, Diaconescu, Cantor, and the
  irrationality of √2.
- Integers, division, lists, vectors and truncations.

### Programs

- Methods with `requires`, `ensures` and loop invariants, proved in cute
  and written as C with ACSL contracts, which Frama-C proves again.
- Contracts read from C headers and from heff, to prove that calls fit
  together.

### Tools

- `cute check` goes on past a mistake, and shows the goal and what is in
  scope at each `?hole`.
- `cute serve` answers editors: goals, tries, types and names.
- `cute doc` writes a library's pages, with each box drawn.

### Known limits

- The kernel has no formal proof of soundness.
- There is no archive for Windows.
- A bracket left open stops the reading of its file.
