open import Fragment.Contexts

module Fragment.EqualParts where

open import Equality
open import Fragment.Functions
open import Fragment.Pairs
open import Fragment.Paths
open import Fragment.Places
open import Fragment.Universes
open import Fragment.Induction
open import Fragment.Shapes
open import Fragment.AllShapes
open import Fragment.Parts
open import Terms.Larger

private variable
  m n : Nat

module _ {Ω : Con} where
  open Hold (model Ω)

  -- How a type is built, in any context
  built : Ty Ω i → Form Ω i
  built A = Shape.form (Shapes.at (every-ty A) id (Worlds.some-world (every-con Ω) id))

  functions-built : {A : Ty Ω i} {B : Ty (Ω ▷ A) j} (s : k ≡ larger i j) → built (Π A B s) ≡ functions A B
  functions-built refl = refl

  of-functions : {A : Ty Ω i} {B : Ty (Ω ▷ A) j} {s : k ≡ larger i j} {A' : Ty Ω m} {B' : Ty (Ω ▷ A') n} {s' : k ≡ larger m n} → Π A B s ≡ Π A' B' s' → dependent A B ≡ dependent A' B'
  of-functions {k = k} {A = A} {B} {s} {A'} {B'} {s'} e = taken (trans (sym (functions-built s)) (trans (cong built e) (functions-built s')))
    where
    taken : _≡_ {A = Form Ω k} (functions A B) (functions A' B') → dependent A B ≡ dependent A' B'
    taken refl = refl

  pairs-built : {A : Ty Ω i} {B : Ty (Ω ▷ A) j} (s : k ≡ larger i j) → built (Σ A B s) ≡ pairs A B
  pairs-built refl = refl

  of-pairs : {A : Ty Ω i} {B : Ty (Ω ▷ A) j} {s : k ≡ larger i j} {A' : Ty Ω m} {B' : Ty (Ω ▷ A') n} {s' : k ≡ larger m n} → Σ A B s ≡ Σ A' B' s' → dependent A B ≡ dependent A' B'
  of-pairs {k = k} {A = A} {B} {s} {A'} {B'} {s'} e = taken (trans (sym (pairs-built s)) (trans (cong built e) (pairs-built s')))
    where
    taken : _≡_ {A = Form Ω k} (pairs A B) (pairs A' B') → dependent A B ≡ dependent A' B'
    taken refl = refl

  of-paths : {A A' : Ty (Ω ▷I) i} {s : Tm Ω (A [ ⟨ start ⟩I ]T)} {f : Tm Ω (A [ ⟨ finish ⟩I ]T)} {s' : Tm Ω (A' [ ⟨ start ⟩I ]T)} {f' : Tm Ω (A' [ ⟨ finish ⟩I ]T)} →
    Path A s f ≡ Path A' s' f' → between-ends A s f ≡ between-ends A' s' f'
  of-paths {i = i} {A} {A'} {s} {f} {s'} {f'} e = taken (cong built e)
    where
    taken : _≡_ {A = Form Ω i} (paths A s f) (paths A' s' f') → between-ends A s f ≡ between-ends A' s' f'
    taken refl = refl

  functions-apart : {A : Ty Ω i} {B : Ty (Ω ▷ A) j} {s : suc k ≡ larger i j} → U k ≡ Π A B s → Never
  functions-apart {k = k} {A = A} {B} {s} e = apart (trans (cong built e) (functions-built s))
    where
    apart : _≡_ {A = Form Ω (suc k)} universe (functions A B) → Never
    apart ()

  pairs-apart : {A : Ty Ω i} {B : Ty (Ω ▷ A) j} {s : suc k ≡ larger i j} → U k ≡ Σ A B s → Never
  pairs-apart {k = k} {A = A} {B} {s} e = apart (trans (cong built e) (pairs-built s))
    where
    apart : _≡_ {A = Form Ω (suc k)} universe (pairs A B) → Never
    apart ()

  paths-apart : {A : Ty (Ω ▷I) (suc i)} {s : Tm Ω (A [ ⟨ start ⟩I ]T)} {f : Tm Ω (A [ ⟨ finish ⟩I ]T)} → U i ≡ Path A s f → Never
  paths-apart {i = i} {A} {s} {f} e = apart (cong built e)
    where
    apart : _≡_ {A = Form Ω (suc i)} universe (paths A s f) → Never
    apart ()

  ends-apart : start {Ω} ≡ finish → Never
  ends-apart e = apart (cong (λ r → kind Ω (Ends.end (every-int r) id (Worlds.some-world (every-con Ω) id))) e)
    where
    apart : low ≡ high → Never
    apart ()
