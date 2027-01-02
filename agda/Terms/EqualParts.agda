module Terms.EqualParts where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
import Syntax.Functions as S
import Syntax.Pairs as S
open import Syntax.Paths
open import Syntax.Universes
open import Syntax.Marked
open import Terms.Larger
open import Terms.TwoUniverses
open import Cubes.Forms using (Form; functions; pairs; paths; raised; marked)
open import Built.EqualParts using (equal-functions; equal-pairs; equal-paths; equal-raised; equal-marked; universe-not-functions; universe-not-pairs)
open import Built.EqualParts public using (Faceless; no-variables; place; variable-of)
import Built.EqualParts as B
import Cubes.Decisions

private variable
  k m n : Nat

data Dependent (Γ : Con) : Set where
  dependent : (A : Ty Γ i) → Ty (Γ ▷ A) j → Dependent Γ

data Between (Γ : Con) (i : Nat) : Set where
  between-ends : (A : Ty (Γ ▷I) i) → Tm Γ (A [ ⟨ start ⟩I ]T) → Tm Γ (A [ ⟨ finish ⟩I ]T) → Between Γ i

data Never : Prop where

-- There is only one way from one universe to another.
one-way : (e e' : i ≤ k) → e ≡ e'
one-way same e' = sym (only-same e')
one-way (next e) same = only-same (next e)
one-way (next e) (next e') = cong next (one-way e e')

lowered-lifted : (e : i ≤ k) {A : Ty Γ i} → lowered e {A} ∘ lifted e {A} ≡ id
lowered-lifted e = refl

private
  nothing-left : Cubes.Decisions.⊥ᵖ B.Allowed → Never
  nothing-left ()

  unraised : {A A' : Ty Γ i} → _≡_ {A = Form Γ (suc i)} (raised A) (raised A') → A ≡ A'
  unraised refl = refl

  first-functions : {A A' : Ty Γ i} {B : Ty (Γ ▷ A) i} {B' : Ty (Γ ▷ A') i} → functions A B ≡ functions A' B' → A ≡ A'
  first-functions refl = refl

  second-functions : {A : Ty Γ i} {B B' : Ty (Γ ▷ A) i} → functions A B ≡ functions A B' → B ≡ B'
  second-functions refl = refl

  first-pairs : {A A' : Ty Γ i} {B : Ty (Γ ▷ A) i} {B' : Ty (Γ ▷ A') i} → pairs A B ≡ pairs A' B' → A ≡ A'
  first-pairs refl = refl

  second-pairs : {A : Ty Γ i} {B B' : Ty (Γ ▷ A) i} → pairs A B ≡ pairs A B' → B ≡ B'
  second-pairs refl = refl

  same-number : {A A' : Ty Γ i} → marked m A ≡ marked n A' → m ≡ n
  same-number refl = refl

  unmarked : {A A' : Ty Γ i} → marked m A ≡ marked n A' → A ≡ A'
  unmarked refl = refl

-- A type can be read off from the type that it is in a larger universe, and so can the universe that it came from.
upto-same : Faceless Γ → (e : i ≤ k) {A A' : Ty Γ i} → upto e A ≡ upto e A' → A ≡ A'
upto-same f same h = h
upto-same f (next e) h = upto-same f e (unraised (equal-raised f h))

in-larger-same : Faceless Γ → (e : i ≤ k) {A A' : Ty Γ i} → in-larger e A ≡ in-larger e A' → A ≡ A'
in-larger-same f e h = upto-same f e (unmarked (equal-marked f h))

in-larger-from : Faceless Γ → (e : i ≤ k) (e' : j ≤ k) {A : Ty Γ i} {A' : Ty Γ j} → in-larger e A ≡ in-larger e' A' → i ≡ j
in-larger-from f e e' h = same-number (equal-marked f h)

under-lowered : Faceless Γ → (e : i ≤ k) {A : Ty Γ i} {B B' : Ty (Γ ▷ A) j} → B [ lowered e ]T ≡ B' [ lowered e ]T → B ≡ B'
under-lowered f e h = cong (_[ lifted e ]T) h

private
  module Both (f : Faceless Γ) where
    seconds : (e : i ≤ k) (g : j ≤ k) (g' : m ≤ k) {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {B' : Ty (Γ ▷ A) m} →
      in-larger g (B [ lowered e ]T) ≡ in-larger g' (B' [ lowered e ]T) → dependent A B ≡ dependent A B'
    seconds e g g' {A} {B} {B'} h with in-larger-from (variable-of f _) g g' h
    ... | refl with one-way g g'
    ... | refl with under-lowered f e {B = B} {B'} (in-larger-same (variable-of f _) g h)
    ... | refl = refl

    of-functions : (e : i ≤ k) (e' : n ≤ k) (g : j ≤ k) (g' : m ≤ k) {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {A' : Ty Γ n} {B' : Ty (Γ ▷ A') m} →
      functions (in-larger e A) (in-larger g (B [ lowered e ]T)) ≡ functions (in-larger e' A') (in-larger g' (B' [ lowered e' ]T)) → dependent A B ≡ dependent A' B'
    of-functions e e' g g' {A} {A' = A'} h with in-larger-from f e e' (first-functions h)
    ... | refl with one-way e e'
    ... | refl with in-larger-same f e {A} {A'} (first-functions h)
    ... | refl = seconds e g g' (second-functions h)

    of-pairs : (e : i ≤ k) (e' : n ≤ k) (g : j ≤ k) (g' : m ≤ k) {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {A' : Ty Γ n} {B' : Ty (Γ ▷ A') m} →
      pairs (in-larger e A) (in-larger g (B [ lowered e ]T)) ≡ pairs (in-larger e' A') (in-larger g' (B' [ lowered e' ]T)) → dependent A B ≡ dependent A' B'
    of-pairs e e' g g' {A} {A' = A'} h with in-larger-from f e e' (first-pairs h)
    ... | refl with one-way e e'
    ... | refl with in-larger-same f e {A} {A'} (first-pairs h)
    ... | refl = seconds e g g' (second-pairs h)

-- Types of functions, pairs or paths that are equal have equal parts, in the same universes.
opaque
  unfolding Π Σ

  of-functions : Faceless Γ → {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {A' : Ty Γ m} {B' : Ty (Γ ▷ A') n} {s' : k ≡ larger m n} →
    Π A B s ≡ Π A' B' s' → dependent A B ≡ dependent A' B'
  of-functions f {s = s} {s' = s'} h = Both.of-functions f (first-fits s) (first-fits s') (second-fits s) (second-fits s') (equal-functions f h)

  of-pairs : Faceless Γ → {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {A' : Ty Γ m} {B' : Ty (Γ ▷ A') n} {s' : k ≡ larger m n} →
    Σ A B s ≡ Σ A' B' s' → dependent A B ≡ dependent A' B'
  of-pairs f {s = s} {s' = s'} h = Both.of-pairs f (first-fits s) (first-fits s') (second-fits s) (second-fits s') (equal-pairs f h)

  functions-apart : Faceless Γ → {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : suc k ≡ larger i j} → U k ≡ Π A B s → Never
  functions-apart f h = nothing-left (universe-not-functions f h)

  pairs-apart : Faceless Γ → {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : suc k ≡ larger i j} → U k ≡ Σ A B s → Never
  pairs-apart f h = nothing-left (universe-not-pairs f h)

of-paths : Faceless Γ → {A A' : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} {s' : Tm Γ (A' [ ⟨ start ⟩I ]T)} {e' : Tm Γ (A' [ ⟨ finish ⟩I ]T)} →
  Path A s e ≡ Path A' s' e' → between-ends A s e ≡ between-ends A' s' e'
of-paths f h = taken (equal-paths f h)
  where
  taken : {A A' : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} {s' : Tm Γ (A' [ ⟨ start ⟩I ]T)} {e' : Tm Γ (A' [ ⟨ finish ⟩I ]T)} →
    paths A s e ≡ paths A' s' e' → between-ends A s e ≡ between-ends A' s' e'
  taken refl = refl

paths-apart : Faceless Γ → {A : Ty (Γ ▷I) (suc i)} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} → U i ≡ Path A s e → Never
paths-apart f h = nothing-left (B.universe-not-paths f h)

ends-apart : Faceless Γ → start {Γ} ≡ finish → Never
ends-apart f h = nothing-left (B.ends-apart f h)
