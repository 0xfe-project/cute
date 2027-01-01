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
open import Fragment.Parts
open import Fragment.FunctionShapes
open import Fragment.PairShapes
open import Fragment.PathShapes
open import Fragment.UniverseShapes

model : Con → Model
model Ω = record { sorts = sorts Ω ; substitutions = substitutions Ω ; contexts = contexts Ω ; places = places Ω ; functions = functions-model Ω ; pairs = pairs-model Ω ; paths = paths-model Ω ; universes = universes-model Ω }

module _ {Ω : Con} where
  open Hold (model Ω)

  -- How a type is built, in any context
  built : Ty Ω i → Form Ω i
  built A = Shape.form (Shapes.at (every-ty A) id (Worlds.some-world (every-con Ω) id))

  of-functions : {A A' : Ty Ω i} {B : Ty (Ω ▷ A) i} {B' : Ty (Ω ▷ A') i} → Π A B ≡ Π A' B' → dependent A B ≡ dependent A' B'
  of-functions {i = i} {A} {A'} {B} {B'} e = taken (cong built e)
    where
    taken : _≡_ {A = Form Ω i} (functions A B) (functions A' B') → dependent A B ≡ dependent A' B'
    taken refl = refl

  of-pairs : {A A' : Ty Ω i} {B : Ty (Ω ▷ A) i} {B' : Ty (Ω ▷ A') i} → Σ A B ≡ Σ A' B' → dependent A B ≡ dependent A' B'
  of-pairs {i = i} {A} {A'} {B} {B'} e = taken (cong built e)
    where
    taken : _≡_ {A = Form Ω i} (pairs A B) (pairs A' B') → dependent A B ≡ dependent A' B'
    taken refl = refl

  of-paths : {A A' : Ty (Ω ▷I) i} {s : Tm Ω (A [ ⟨ start ⟩I ]T)} {f : Tm Ω (A [ ⟨ finish ⟩I ]T)} {s' : Tm Ω (A' [ ⟨ start ⟩I ]T)} {f' : Tm Ω (A' [ ⟨ finish ⟩I ]T)} →
    Path A s f ≡ Path A' s' f' → between-ends A s f ≡ between-ends A' s' f'
  of-paths {i = i} {A} {A'} {s} {f} {s'} {f'} e = taken (cong built e)
    where
    taken : _≡_ {A = Form Ω i} (paths A s f) (paths A' s' f') → between-ends A s f ≡ between-ends A' s' f'
    taken refl = refl

  functions-apart : {A : Ty Ω (suc i)} {B : Ty (Ω ▷ A) (suc i)} → U i ≡ Π A B → Never
  functions-apart {i = i} {A} {B} e = apart (cong built e)
    where
    apart : _≡_ {A = Form Ω (suc i)} universe (functions A B) → Never
    apart ()

  pairs-apart : {A : Ty Ω (suc i)} {B : Ty (Ω ▷ A) (suc i)} → U i ≡ Σ A B → Never
  pairs-apart {i = i} {A} {B} e = apart (cong built e)
    where
    apart : _≡_ {A = Form Ω (suc i)} universe (pairs A B) → Never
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
