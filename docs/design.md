# The design of cute

## What is trusted

| Part | If it is wrong |
|---|---|
| `src/cute/kernel/` | a false proof may be accepted |
| `src/cute/emit/` | the program written may not be the one proven |
| `src/cute/elab/`, `src/cute/syntax/` | something right is refused, or an error is hard to read |

`Kernel.admit` rechecks every declaration the elaborator makes from the start.

The kernel has no formal proof of soundness. What stands in for one: independent audits, random terms and their mutants (`test/fuzz.hf`), substitution commuting with evaluation (`test/coherence.hf`), and Cubical Agda rechecking all of `lib` in CI. `examples` are not rechecked there: Agda runs out of memory comparing unary 2⁶³.

The holes audits found had one cause: a shortcut that holds only under a condition that was not checked in full. A new shortcut in the kernel needs its condition written down, and a case where the condition fails in `test/Programs/Refusals.ct` or `test/soundness.hf`.

The writers of heff and C are not proven either. CBMC and Frama-C check the contracts of the C, the heff checks its own as it runs, and the C is tested under ASan and UBSan.

## Theory

De Morgan cubical type theory with `transp` and `hcomp`, as in Cubical Agda.

- **Higher inductive types** take constructors with any number of dimensions and a boundary, and may have parameters and indices. The kernel finds which parameters are indices. A constructor does not fix an index; it takes an equation, as `cons-at` takes `n ≡ suc m`.
- **Universes** are not cumulative. `Raise A` in `lib/Cute/Raise.ct`, an ordinary `data`, moves a type up.
- **Levels** are variables, as in Agda. A level name in a type is a parameter of the definition. A level is written `ℓ`, a number, `ℓ + 1`, `ℓ ⊔ ℓ'` or `_`. Those not written are inferred, the least one if nothing settles them; a written `_` that nothing settles is an error.
- **`hcomp` in the universe** is a type of its own, joined to the matching `Glue` by a path only.
- **Faces** are interval formulas: `i ∧ ~i` never holds, but is not equal to `0`.
- **Numerals** of `ℕ` are integers in the kernel. `accelerate` ties a definition to a built-in operation once the kernel has checked its recursion equations.

## Syntax

As in Agda, except:

- Parameters left of the colon are in scope in the clauses, which do not repeat them. A recursive call still gives them.
- `◌` marks the arguments of an operator, `◌+◌`, and leaves an argument out of any expression: `(◌+ 1)`, `(p ◌)`. Its scope is the nearest brackets. `_` means only "infer this".
- `(x : A) × B` is a Σ type, `(a , b , c)` a tuple, nested to the right, `(e : A)` an annotation, `?name` a hole.
- A numeral is of the type wanted where it stands: `0` in ℕ or ℤ, `-1` in ℤ. `∧` and `∨` join dimensions, and truths where a truth is wanted.
- A clause, a `let` and a `λ` take tuples apart: `let (a , b , c) = e in`, `λ (x , y) → e`. In a `let` and a `λ` the names stand for the parts themselves.
- Faces are written `[ i = 0 ↦ a | j = 1 ↦ b ]`.
- `<= elim e` splits a definition by cases on `e`; the clauses below it are `pattern = e`, or repeat the whole left-hand side. Inside an expression it is `match e of`, with branches `pattern → e`.

### Boxes

`hcomp` puts the lid on a box: walls above the line, the floor below it.

```
◌∙◌ {A : Type ℓ} {a b c : A} (p : a ≡ b) (q : b ≡ c) : a ≡ c
◌∙◌ i <= box
  i = 0 ↦ refl
  i = 1 ↦ q
  ────────────
  p i
```

A wall is a path up from the floor; `box j` names the way up instead. Another line stacks another box, whose floor is the lid below. In an expression it is `box j of`. Type `___` for the line and `cute fmt` draws it.

### Precedence

```
order addition
order multiplication stronger than addition

left ◌+◌ ◌-◌ in addition
left ◌*◌ in multiplication
right ◌∷◌ weaker than addition
```

The relation is not transitive. An expression that does not read in exactly one way is an error. `≡`, `×` and `→` are weaker than every other operator unless declared otherwise. See `test/Programs/Operators.ct`.

### Modules

`open import Cute.Data.Nat` is `Cute/Data/Nat.ct`, looked for in `lib/`, `examples/` and `test/` of the package and in `lib/` of each package it requires. The same module in two places is an error.

`import M`, `import M as N`, `open import M`, and with it `using (a; b)`, `hiding (a)`, `renaming (a to b)` and `public` mean what they do in Agda. Every name carries its module, `Cute.Path.ap`, so a name two open modules share is an error only where it is used. See `test/Programs/Modules.ct`.

`namespace N where` puts definitions under `N`. `open N` reaches the end of the file, `open N in e` only `e`, and `<= open N` the clauses below it.

### Clauses

`f p = e` answers. `f p <= rule` changes the goal, and the clauses indented below it go on from there:

| Rule | |
|---|---|
| `unfolding a b`, `folding a` | lets `opaque` definitions unfold below, or not |
| `elim x` | splits `x` now |
| `intro` | takes one more argument |
| `match e` | splits on the value of `e` |
| `open N` | opens a namespace |
| `box` | builds the goal as a lid |

```
thm : (n : ℕ) → double (suc n) ≡ suc (n + suc n)
thm n <= elim n
  thm zero <= unfolding double
    thm zero = refl
  thm (suc n) <= unfolding double
    thm (suc n) = refl
```

Unfolding is the elaborator's business alone: the kernel sees every definition. See `test/Programs/Unfolding.ct` and `test/Programs/Refinement.ct`.

### Recursion

Clauses compile to eliminators, so every definition ends. A recursive call takes a part of an argument, any number of constructors down. For calls more than one down, the arguments before the recursive one must stay the same, and HITs, types with indices and arguments under a function are not supported. Mutual and nested types are written as one family over an index, as in `lib/Cute/Data/Rose.ct`.

### Linear arithmetic

`linear h1 h2 …` proves `<=`, `<`, `=`, `≠` and their conjunctions over the integers, from the hypotheses given and then from those in scope. A checker proven in `lib/Cute/Data/Linear.ct` rechecks what it finds. It rounds, but not completely: some contradictions that hold only over the integers are not found.

## Verified programs

`lib/Cute/Verify/` holds a small imperative language, its semantics, its weakest preconditions, and the proofs that a `Verified` program does not fault, meets its contract and ends.

- A contract must mean something: each array read in range, each divisor not zero. `Meaningful` asks for it.
- A caller sees only the contract of what it calls. `lent a` leaves an array as it is; `given a` may write to it. Arrays passed together must differ.
- `Recursive` programs give a variant that falls at each call. Running out of C stack is not covered.

What to write is said in a `.ct` file, for `cute emit FILE`:

```
trust Cute.Verify.Soundness

emit larger binary-search
  heff with full contracts to "heff"
  c with cbmc contracts up to 6 to "c/cbmc"
  c with acsl contracts to "c/acsl"
```

- heff takes `full`, `boundary` or `without contracts`; C takes `acsl`, `cbmc … up to N` or `without contracts`. `N` is the longest array CBMC tries.
- `without contracts` leaves the preconditions out of the output: the caller has to read them in the source.
- All a program calls must be emitted by the same file to the same directory, and a directory belongs to one file: a later one overwrites it.
- `emit unproven f` is the only way to write a program that is not proven. The first line of each file says which it is, and names the postulates used.
- A program whose contract speaks of the old elements of an array cannot be called by one emitted for CBMC.
