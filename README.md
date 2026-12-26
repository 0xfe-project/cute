# cute

A proof assistant for cubical type theory, written in heff: a small kernel, higher inductive types, elaboration, controlled unfolding, and a library that proves programs correct and writes them as heff or C.

It needs heff 0.8.3 or later.

```sh
heff build
.heff/bin/cute check examples/Search.ct    # check proofs
.heff/bin/cute fmt FILES                    # draw the lines of boxes
.heff/bin/cute emit examples/Info.ct        # write examples/heff and examples/c
.heff/bin/cute agda lib/Cute/Univalence.ct univalence.agda   # write Cubical Agda, for Agda to recheck
heff test                                   # every test
```

| Where | What |
|---|---|
| `src/cute/kernel/` | the trusted core: interval, evaluation, conversion, type checking |
| `src/cute/syntax/` | readers of the surface syntax and of the `.sexp` interchange format |
| `src/cute/elab/` | the elaborator; the kernel rechecks all it makes |
| `src/cute/emit/` | writes heff and C |
| `lib/Cute/` | paths, equivalences, univalence, HITs, integers and linear arithmetic, program verification |
| `examples/` | verified programs |
| `docs/design.md` | what is trusted, and the rules of the language |

## A verified program

`fill` writes `what` into every cell of an array. The program and its contract are in [`examples/Fill.ct`](examples/Fill.ct), the precondition first and then the postcondition:

```
(relation equal (current count) (size cells))
(conjunction (relation equal (current at) (size cells))
   (every (number (pos 0)) (size cells)
      (relation equal (current-element cells (bound 0)) (current what))))
```

`fill : Verified standalone fill-names`, in the same file, is the proof. Written as C for Frama-C, the contract becomes:

```c
/*@
    requires \valid(cells + (0 .. cells__length - 1)) && cells__length <= 9223372036854775807;
    requires count == cells__length;
    assigns cells[0 .. cells__length - 1];
    ensures \result == cells__length;
    ensures (\forall integer k__0; 0 <= k__0 < cells__length ==> (cells[k__0] == what));
*/
uint64_t fill(int64_t what, uint64_t count, int64_t *cells, uint64_t cells__length);
```

Written as heff there is `fill` itself, `fill__guarded`, which checks the precondition before it runs, and `fill__checked`, which checks the precondition, the postcondition and the loop invariants as it runs.

The whole output, which the tests compare each time: [heff](test/outputs.golden/fill-heff.txt), [C for Frama-C](test/outputs.golden/fill-acsl.txt), [C for CBMC](test/outputs.golden/fill-cbmc.txt). [`examples/Info.ct`](examples/Info.ct) says what to write.

## Use in a project

`require` cute in `package.hf` and fetch it with `heff get`, as for any heff package; `replace` points to a directory on the same machine. Files go in `lib/`, and their path is their module name:

```
open import Cute.Data.Nat      -- lib/Cute/Data/Nat.ct
```

## Theorems

| Theorem | Module | Name |
|---|---|---|
| univalence | `Cute.Univalence` | `univalence` |
| Hedberg | `Cute.HLevel` | `hedberg` |
| π₁(S¹) ≃ ℤ | `Cute.HITs.Fundamental` | `loops-are-integers` |
| π₂(S²) ≃ ℤ | `Cute.Theorem.Sphere` | `second-homotopy-group` |
| the Brunerie number is -2 (the 2 of π₄(S³) ≃ ℤ/2), by computation | `Cute.Theorem.Brunerie` | `brunerie-is-minus-two` |
| the degree of a 2-loop of S², 1 for the generator by computation (by cute alone: Agda does not finish in a minute) | `Cute.Theorem.Degree`, `Programs.Degree` | `degree`, `once-is-one` |
| the total space of the Hopf fibration is S¹ ∗ S¹ | `Cute.Theorem.Hopf` | `hopf-total` |
| S¹ ∗ B ≃ Σ(ΣB), so S¹ ∗ S¹ ≃ S³ | `Cute.Theorem.Join` | `circle-join`, `circles-join` |
| the total space of the Hopf fibration is S³ | `Cute.Theorem.Join` | `hopf-sphere` |
| flattening over a suspension | `Cute.HITs.Flattening` | `flattening` |
| Eckmann–Hilton | `Cute.Theorem.EckmannHilton` | `eckmann-hilton` |
| the torus ≃ S¹ × S¹ | `Cute.Theorem.Torus` | `torus-is-two-circles` |
| Diaconescu | `Cute.Theorem.Diaconescu` | `choice-decides` |
| the integers as a HIT are ℤ | `Cute.Theorem.Signed` | `ℤ-is-Signed` |
| Cantor | `Cute.Theorem.Cantor` | `cantor` |
| there are infinitely many primes | `Cute.Theorem.Primes` | `primes-without-end` |
| √2 is irrational | `Cute.Theorem.RootTwo` | `root-two-is-irrational` |
