# Changelog

## Unreleased

- `cute init` uses version 0.1.2 of the standard library.
- The kernel no longer accepts a proof of `Empty` made from two `unglue`s whose
  glued types have different maps. It compared the two without looking at the maps,
  also where the glued types had already become the types at their sides.

## 0.7.3

- cute looks for the modules of `Builtin` in the directory `builtin` beside its
  `bin`, and no longer in `lib`. The cute that `heff install` builds from the
  source therefore finds them. Before, it said that there is no module
  `Builtin.Nat`.

## 0.7.2

- `cute init NAME` makes a new directory `NAME` for the package. Before, it wrote
  the files into the current directory. `cute init` without a name still does.
- `cute serve` says which module and definition a hole, problem or note is in, as
  `(in "Algebra.Group" "inverse")`.
- A recursive call with holes as its arguments is accepted where the goal says
  what they are, as in `ap suc (comm ?a ?b)`. Before, `add ?a ?b = add n m` was
  read as `?a = 0` and `?b = add n m`, for other calls as well.
- In the clauses of `elim`, the goal and the context show hidden variables of the
  signature by their own names. Before, they could be shown by the name of
  another variable, as in `f : x → x`.

## 0.7.1

- A hole stays a hole if its value follows from the goal, as in
  `ap suc (same ?m)`. Before, the file was accepted although `?m` was still
  in it, and editors could not ask about the hole. The value is now shown with
  the goal, as `found: n`, and `cute serve` sends it as `(found "n")`.
- Goals and error messages show a recursive call by the name of the function, as
  in `a + b ≡ a + b`, where they showed an `elim` with all its cases before.
- `normal` in `cute serve` shows the variables of a clause by their names, and
  not as `<free>`.

## 0.7.0

- A data type is now a namespace that contains its constructors: `ℕ.suc` is
  `suc`. Where an element of a data type is expected, names are also looked up
  in the namespace of that type, without `open`.
- `import M` without `open` no longer brings the constructors of `M` into
  scope. They are still found where the type is known. Otherwise write `M.suc`.
- Operators are found in the same way: `three : ℕ` can be defined by
  `three => 1 + 2` without `open ℕ`.
- A precedence now belongs to the symbol, such as `+`, and not to one definition
  of it.
- `x M.· y` also works if `M` is a definition or bound by `let`.
- `open M in e` opens a record as well as a namespace. Write this instead of
  `open Monoid M in e`.
- In the pages that `cute doc` writes, operators and fields link to the
  definition that is meant. Before, `*` on ℕ could link to the one on ℤ.
- `cute init` uses version 0.1.1 of the standard library.
- A call of a function in its own definition can have holes for its arguments,
  as in `add ?k ?m`. Before, this was an error, and none of the other holes of
  the definition were reported. Whether the argument is smaller is checked when
  the hole is filled.
- Errors about modules, packages and contracts, and those in `.sexp` files, now
  have a code and an entry in the reference too.
- Mistakes that only the kernel finds have their own codes instead of `C0901`:
  `C0315` for a `transp` along a line that is not constant where it must be,
  `C0316` for sides that do not agree, and `C0418` for the clause of a path
  constructor that does not agree with the clauses for its ends.
- A `glue` without a side for each face of its type is now an error, `C0317`.
  Before, it could stop cute with a stack overflow.
- Fixed a crash, `not a point of 𝕀`, when a value was left out or proved by a
  lemma such as `linear`, and its type contained a variable of the interval.
- `#normal` now rejects terms that the kernel rejects. Before, it printed a value
  for a `transp` along a line that is not constant where it must be.

## 0.6.1

- Fixed a bug in the kernel: transport along a line of `Glue` types, or of
  compositions of types, could give a wrong value or stop cute with
  `unglueing what is not glued`. This happened if the types were constant on
  the face that `transp` was given, but their parts were not.
- Each release has a file `SHA256SUMS` with the checksums of the programs.

## 0.6.0

- The standard library is no longer part of cute, but the package `std` at
  <https://github.com/0xfe-project/cute-std>. Only the modules whose names begin
  with `Builtin` come with cute. To keep using the others in an existing
  package, run `cute get github.com/0xfe-project/cute-std`.
- `cute init` makes a directory a package that requires `std`, and `cute sync`
  then fetches it.

## 0.5.0

- The 21 modules that cute itself uses are now called `Builtin`, so that the
  rest of the library can become a package of its own. `Cute.Data.Nat` becomes
  `Builtin.Nat`, and `Cute.Path` becomes `Builtin.Path`. From `Cute.Data`, this
  concerns `Bool`, `Discrete`, `Empty`, `If`, `Int`, `Integer`, `List`, `Maybe`,
  `Nat`, `Order`, `Rune`, `Scalar`, `String`, `Sum`, `Unit` and `Utf8`, and from
  `Cute`, `Contract`, `Equiv`, `HLevel`, `Path` and `Refusal`. All other
  modules keep their names.
- A package can have a name that is not its git URL. Its `cute.mod` says
  `package std`, and packages that use it write
  `require std 0.1.0 from example.org/cute-std`. `cute get` writes this line.
- `cute sync` fetches the packages that `cute.mod` requires. Before, this was
  `cute get` without a package.
- `cute check`, `cute fmt` and `cute doc` use all files under `lib` if no files
  are named.
- The Linux and macOS programs run on every processor of their kind. Before,
  `cute` stopped with `Illegal instruction` on some x64 processors.
- `cute doc --link Builtin=https://example.org/docs` links to pages on another
  site, so that each package can publish its own documentation.

## 0.4.1

- `Cute.Theorem.FourthGroupModuloTwo` proves that the fourth homotopy group of
  the 3-sphere is the group of the integers modulo 2. On the way there,
  `Cute.Theorem.ThirdGroup` proves that the third homotopy group of the 2-sphere
  is infinite cyclic, and `Cute.Algebra.TwoElements` that any two groups with two
  elements are isomorphic.
- Definitions after `where` that all the clauses of a rule share now use the
  arguments of the clause. Before, a recursive call that changed an argument
  still used its first value in them, so that the function had a wrong value
  without an error. In other cases cute refused correct definitions.

## 0.4.0

- `Cute.Theorem.FourthGroup` proves that the fourth homotopy group of the
  3-sphere is not trivial.
- Every error has a code, as in `error[C0301]: …`. Advice on how to fix it is on
  a separate line, `help: …`. The new reference page Errors explains each code
  with an example. The answers of `cute serve` include `(code …)` and `(help …)`.
- A field is written directly after its record: `M.unit`, `G.monoid.unit`.
  `N.x` now always means the `x` inside `N`, whether `N` is a module, a
  namespace, a record type or an element of one, and the nearest `N` counts.
  `M .unit` still works, and `cute fmt` rewrites it. The space stays in a
  clause that defines a field, `f x .unit => e`.
- `(open M : Monoid ℓ)` binds an argument and opens it, so that its fields and
  operators can be used without `M .` in everything that follows. `open Monoid M
  in e` does the same for `e` only.
- If `M` is an argument of a record type, `x M.· y` means `M.◌·◌ x y`.
- `Empty`, `¬◌` and `absurd` moved from `Cute.Data.Bool` to `Cute.Data.Empty`,
  and `Unit` moved to `Cute.Data.Unit`. Import these modules where you use them.
  `x ≢ y` is new, and means `¬ x ≡ y`.
- `A ≃ B` is a record. Write `e.map` and `e.is-equivalence` for `e.1` and
  `e.2`, and `equivalence f h` for the pair `(f , h)`. `Glue` takes such a record
  as well as a pair. To compute with a transport between equivalences, start
  with `<= unfolding ◌≃◌`.
- `Homomorphism` and `Isomorphism` are records. Write `f.map`,
  `f.preserves-unit` and `f.preserves-product` for `f.1`, `f.2.1` and `f.2.2`,
  and `e.equivalence` for the `e.1` of an isomorphism. `Preserves` is gone, and
  `homomorphism-path` takes a path between the functions.
- `Inverse` is a record with the fields `element`, `on-left` and `on-right`.
  `NormalSubgroup` is a record that has the fields of `Subgroup` and `is-normal`.
  Write `N.subgroup` for `N.1`, and `normal-subgroup S h` for the pair `(S , h)`.
- `◌` can be nested in brackets: `ap (suc (suc ◌)) p` means
  `ap (λ x → suc (suc x)) p`. The function begins at the nearest brackets where
  a function is expected. In `PathP (Vector A (e ◌)) v w` and in `transp`, it is
  the line of types.
- On the pages of `cute doc`, hovering over a name also shows the goal at that
  position, below the names in scope.
- The documentation and the error messages are rewritten in plainer English. The
  tutorial now follows one proof, and [The interval](docs/reference/interval.md)
  is a page of the reference.

## 0.3.0

Proofs are written as ordinary functions and as steps that show each goal,
without tactics, and packages no longer need heff.

### What to change in a file for 0.2.0

- `package.hf` becomes [`cute.mod`](docs/reference/packages.md), and `cute get`
  takes the place of `heff get`.
- `import Cute.Tactic.Linear` becomes `import Cute.Reasoning.Linear`, and
  `linear` alone becomes `linear ⋆`. It uses only what it is given: `linear p`,
  or `linear (p , q)`.
- A tactic becomes a function: `Cute.Tactic` and `Cute.Quoted` are gone.
- An operator declared weaker than one of `≡`, `×` and `→` has to say how it
  stands to the others where they meet.

### All that changed

- A package is described by a [`cute.mod`](docs/reference/packages.md), no longer
  by heff's `package.hf`, which cute does not read any more. It says which cute
  the package is for, and an older one refuses it and says so.
- `cute get` fetches the packages that `cute.mod` requires, so heff is not needed
  to use them. `cute get example.org/name` requires one more. What was fetched is
  recorded in `cute.sum`.
- A line indented wrongly is told once, and what is on it and around it is read
  all the same. So is a `where` that is missing, or has nothing below it.
- A parser made with `Cute.Parsing` takes about a quarter of the memory it took,
  and a sixth less time: it builds of a rule only what is reached, and looks the
  kinds of tokens up by their first character.
- Ways to write a proof are under `Cute.Reasoning`, one module for each kind of
  statement ([more](docs/reference/reasoning.md)): chains `a ≡⟨ p ⟩ b ∎` in
  `Path`, `A ≃⟨ e ⟩ B ≃∎` in `Equivalence`, `a ≤⟨ p ⟩ b <⟨ q ⟩ c ≤∎` in
  `Order`, runs `a ⟶⟨ s ⟩ b ⟶∎` of any relation in `Steps`, and steps from goal
  to goal, `A ▸⟨ s ⟩ B`, in `Goal`, with `rw (◌ + 1 ≤ z) p` to rewrite by `p`.
- `linear` is an ordinary function, in `Cute.Reasoning.Linear`. It takes what it
  is to use as one argument: `linear p`, `linear (p , q)`, or `linear ⋆` for
  nothing. It no longer looks for facts in scope, shows no functions, and gives
  a contradiction only as `absurd (linear p)`. It knows division without an
  import. What was in `Cute.Data.Linear` is in `Cute.Reasoning.Linear.Checking`.
- `tactic`, `Cute.Tactic` and `Cute.Quoted` are gone. What a tactic did, a
  lemma does that states its goal through a function.
- Where a lemma states its goal through a function, `meaning p`, and `p` is not
  given, cute [reads the goal back](docs/reference/reading-back.md) through the
  clauses of that function.
- A lemma can refuse a use with a message of its own, by a hidden condition
  that comes out as `Refused why`, from `Cute.Refusal`.
- `f ?a` and `f ?b` are no longer taken for equal by `?a = ?b` before all else
  has been tried, where `f` tells cases of its argument apart.
- `≃` is weaker than `×`: `A × B ≃ B × A` needs no brackets.
- An operator declared weaker than `≡`, `×` or `→` is weaker than every other
  operator, as these are, unless declared otherwise. How it stands to the rest
  of these three has to be declared too: without that, `A × B & C` is an error
  where it was read as `A × (B & C)`.
- `examples/SmallStep.ct` has the steps of a small language, runs written as
  chains of steps, and a proof that every run to a number gives the same one.
- On the pages of `cute doc` the names bound by a row that begins with a bracket,
  as `(suc n) => …`, say their types too, and so do those a row never uses.
- On the pages of `cute doc` the names that `include … renaming … as …` gives
  have a place of their own, to which links to them go. A field taken in under
  its own name leads to the record that wrote it.
- Where a lemma after `<=` leaves only one thing to show, its clauses may go
  without the name.
- `Cute.Parsing.Accepted` proves, for every grammar written as data in which
  the check finds no fault, that its parser reads what the grammar describes,
  as the value it describes, and nothing else, and that a mistake is told
  exactly where the grammar does not describe the tokens.
- `Cute.Parsing.Texts` says the same of texts: their tokens have the roles
  that the grammar gives them. `written-with` gives a grammar written as data
  the rules for the characters of its tokens.
- A character that begins no token is never taken for a word of the grammar.
  It was taken for one whose number was 0, as `rrkzim`.
- A character as a bracket is refused, as one outside a token already was.
- `#extract` leaves out arguments and fields that no result depends on. What
  a parser keeps only to be checked for ambiguity is no longer computed when
  it runs: a large grammar starts seven times as fast.
- In `Cute.Parsing`, a token that the grammar asks for is read, also when the
  comments have it after `but-not`. It was skipped.
- `examples/Parsing/Heff.ct` is a grammar of heff, the largest example of the
  library, with what makes lines and strings with expressions ready for it.
- A parser whose grammar has circles within circles starts sooner, and costs
  less the first time it reads something nested deeper than before.

## 0.2.0

Cases are told apart by rules, algebra stands on records, and cute reads its
files by a parser written and checked in cute.

### What to change in a file for 0.1.0

- Clauses answer with `=>`, no longer `=`.
- Only a rule tells cases apart. Clauses such as `f zero => …` need
  `f n <= elim n` above them, and the message says what to write. A pair,
  `⋆` and a type with a single constructor are still taken apart anywhere.
- Clauses under a rule say all the arguments, and after a `|` what was taken
  apart that is none of them.
- `match e of` and `box j of` are gone. What they did in an expression, a
  definition after `where` does, by clauses or by `<= box`.
- What stands after `where` is a definition: it has a type, may take
  arguments, is written by clauses, and may call itself. `where x = e` is
  gone. It may stand below the clauses of any rule, for all of them.
- The element of `Unit` is `⋆`, no longer `star`.
- `linear` is a tactic written in cute, and no longer a keyword: import
  `Cute.Tactic.Linear` where it is used.
- `String` and `Rune` are types of their own. A string is bytes, as in heff,
  and no longer a list of numbers. `Cute.Data.String` takes the place of
  `Cute.Data.Text`, and `#write` wants a `String`.
- A level that nothing settles is an error where it was left out. It was
  taken to be 0.

### The language

- `<= elim e` changes the goal and the arguments to what `e` came to, also
  when `e` is no variable, and `<= elim e in p` names the equation.
  `<= elim m n` takes several apart in turn, with one row of clauses; what is
  computed stands in brackets, `<= elim (f n)`.
- `<= two-steps n` takes `n` apart by an eliminator of one's own, whose result
  is `P n`. `P` is found from the goal, as for `elim`. A clause has the pattern
  of its case, `(suc (suc m)) | h => …`, or its name, `.further n m h`.
- `<= lemma a` shows the goal by a lemma. What it still asks for is shown
  below, by clauses named after its parameters, `.name x => …`.
- `<= split` builds a pair by clauses for `.1` and `.2`, and a record by a
  clause for each field.
- `record Monoid ℓ : Type (ℓ + 1) where` names the fields of a type, and
  `M .unit` takes one. `include Monoid ℓ as monoid` takes the fields of another
  record in, and `Monoid ℓ with [ .Element => A ]` is the type of those with a
  field fixed.
- `[ a , b , c ]` and `[ ]` write lists, and other types with `nil` and
  `◌∷◌`, in expressions and patterns.
- `'a'` is a rune, and strings have the escapes `\r`, `\xNN` and `\u{…}`.
- `Pointed ℓ`, `Pointed (ℓ + 1)` and `Pointed 0` give a definition its
  levels, in place of `(Pointed : Type (ℓ + 1))`.
- `tactic f : List Given → Tactic` makes a tactic of a function in cute. It
  asks about the goal and what is in scope, and gives a proof as data. See
  `Cute.Tactic`, and `Cute.Tactic.Assumption` for a small one.
- `<= intro` works below a clause with `|`: `x | zero => …`.
- An argument inferred by computing a type keeps its level, and one read off
  the goal no longer ends `cute` with `out of scope`.

### The library

- `Cute.Algebra`: monoids, groups, abelian groups, rings and commutative
  rings, as records, with their basic laws. Among them are ℕ, ℤ, lists as the
  free monoid, the loops of a space and the ways to exchange the elements of a
  set. Isomorphic monoids and isomorphic groups are equal.
  Subgroups, kernels and images, quotients by a normal subgroup, and the
  first isomorphism theorem. Free groups, Cayley's theorem, the integers
  modulo a number, and the fundamental group of the circle as ℤ.
- `Cute.Parsing`: grammars written as they are read, checked for clashes when
  they are checked. `Cute.Parsing.Described` has grammars as data and says what
  each describes, and `Cute.Parsing.Unambiguous` proves that one in which the
  check finds nothing wrong reads no tokens in two ways.
  `tokens-after` goes on with a token that an earlier text left unfinished.
- `Cute.HITs.Quotient`: the quotient of a type by a relation, as a set.
- `Cute.Theorem.HomotopyGroup`: the homotopy groups of a space, which commute
  from dimension two on, what a function does to them, and the suspension
  from each dimension to the next.
- `append-empty`: a vector followed by nothing is itself.
- Adding and subtracting in ℤ no longer counts down. `m ∸ 0` is `m` by
  computing.

### Programs

- `#extract NAMES as MODULE to "FILE"` writes functions, and all they
  call, as a module of heff. It starts with a stamp of the cute that wrote
  it, and `cute check --kept` fails when it is not up to date.
- A verified method can call another one, by `call` and `callable`, and is
  proved from the contract of what it calls.
- `xs !old i` in the contract of a method, or in an invariant, is what the
  array held when the method started.
- A loop of a method may leave out `decreases`, and then need not end. The
  C of such a method says `terminates \false`.

### Tools

- cute reads its files by a parser written in cute itself, with
  `Cute.Parsing`. All lines that cannot be read are reported at once, not only
  the first, and a bracket never closed costs its definition, not the file.
- `cute check` says which postulates each file rests on, by name, file and
  line, and `cute check --times` which definitions took long.
- `cute check` and `cute doc` read Markdown: the examples in it are
  checked, and shown with links, types and drawings.
- `cute serve` checks again only the definitions that changed, and those
  that rest on them. It says where each hole, problem and note ends.
- `cute serve` answers `(at "FILE" ROW COLUMN)` for any term: its type, what is
  in scope there and what brought it in, and which definition or constructor a
  name means. `(refine HOLE "elim n")` gives what a rule leaves to prove, and
  `(rests "FILE" "NAME")` the postulates one definition rests on.
- The pages of `cute doc` show the type of constructors that are operators,
  as `∷`, and tell constructors of one name apart. `- a` is no longer shown as
  subtraction.
- `λ i → ?hole` where a path is wanted leaves a hole, and is no longer
  called wrong.
- What is not found yet is numbered from 1 in each message: `?1 ≡ ?1`. Messages
  show levels where two types look the same without them.
- `#normal` and `#write` stop at a definition that did not go through, and
  say which, instead of printing all that waits for it.

### Speed

- Two uses of one definition are compared by their arguments before they
  are unfolded, so large proofs are checked much faster.
- `linear` is quick also where a fact is taken many times, as
  for divisions inside each other.
- Long chains of operators are read quickly. The time for `a + a + a …`
  doubled with each `+`.

### Known limits

- The kernel has no formal proof of soundness.
- There is no archive for Windows.
- `linear` leaves out numbers of 300 digits or more, and says so.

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
