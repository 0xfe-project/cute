import Cubes.Decisions

module Valued.PairCarry (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Pairs
open import Syntax.Kan
open import Syntax.PairOperations
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Pairs Variables
open import Valued.Moves Variables
open import Valued.Families Variables
open import Valued.PairFamilies Variables
open import Valued.CarriedPairs Variables decisions

-- Along a line that does not change, with every place reached, a pair is carried to itself.
module _ {Γ : Conᵛ} (K : Familyᵛ Γ i) (c : Unchangingᶠ (K [ pIᵛ ]ᶠ) finish) (t : Tmᵛ Γ (Pairsᵛ K)) where
  open Carry-pairᵛ (K [ pIᵛ ]ᶠ) finish c using (forth; forth-stays; line; result-line; result-unchanging; carried; back-start)

  front-same : forth t [ ⟨ finish ⟩Iᵛ ]ᵛ refl ≡ω part₁ᵛ {A = type-of (domᵛ K)} {type-of (codᵛ K)} t refl refl
  front-same = forth-stays t ⟨ finish ⟩Iᵛ refl refl

  pair-constant : carried t ≡ω t
  pair-constant = transω (same-pairᵛ {A = type-of (domᵛ K)} {type-of (codᵛ K)} front-same (congω (λ v → type-of (codᵛ K) [ ⟨ v ⟩ᵛ ]ᵛᵀ) front-same) (transp-reachedᵛ {A = result-line t} refl))
    (pair-partsᵛ {A = type-of (domᵛ K)} {type-of (codᵛ K)} t)

pair-reached : {Γ : Conᵛ} (F : Familyᵛ (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) (c : Unchangingᶠ F r) (t : Tmᵛ Γ (Pairsᵛ F [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) → r ≡ finish →
  (e : Pairsᵛ F [ ⟨ finish ⟩Iᵛ ]ᵛᵀ ≡ω Pairsᵛ F [ ⟨ start ⟩Iᵛ ]ᵛᵀ) → Carry-pairᵛ.carried F r c t ≡ω t [ idᵛ ]ᵛ e
pair-reached {i = i} {Γ} F r c t f e = from-constant {F} {r} (F [ ⟨ start ⟩Iᵛ ]ᶠ) (constant-family {F = F} {r} c f) f c t e
  where
  from-constant : {F : Familyᵛ (Γ ▷Iᵛ) i} {r : Int ⌊ Γ ⌋} (K : Familyᵛ Γ i) → F ≡ω K [ pIᵛ ]ᶠ → r ≡ finish → (c : Unchangingᶠ F r) (t : Tmᵛ Γ (Pairsᵛ F [ ⟨ start ⟩Iᵛ ]ᵛᵀ))
    (e : Pairsᵛ F [ ⟨ finish ⟩Iᵛ ]ᵛᵀ ≡ω Pairsᵛ F [ ⟨ start ⟩Iᵛ ]ᵛᵀ) → Carry-pairᵛ.carried F r c t ≡ω t [ idᵛ ]ᵛ e
  from-constant K refl refl c t e = pair-constant K c t

pair-moved : {Γ Δ : Conᵛ} (F : Familyᵛ (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) (c : Unchangingᶠ F r) (t : Tmᵛ Γ (Pairsᵛ F [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) (σ : Subᵛ Δ Γ) →
  Carry-pairᵛ.carried F r c t [ σ ]ᵛ refl ≡ω Carry-pairᵛ.carried (F [ σ ↑Iᵛ ]ᶠ) (r [ ⌊ σ ⌋ˢ ]I) (moved-family {F = F} {r} c σ) (t [ σ ]ᵛ refl)
pair-moved F r c t σ = refl

-- Carrying pairs, known only by its laws
opaque
  carryᴾ : {Γ : Conᵛ} (F : Familyᵛ (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) → Unchangingᶠ F r → Tmᵛ Γ (Pairsᵛ F [ ⟨ start ⟩Iᵛ ]ᵛᵀ) → Tmᵛ Γ (Pairsᵛ F [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)
  carryᴾ F r c t = Carry-pairᵛ.carried F r c t

  carryᴾ-syn : {Γ : Conᵛ} (F : Familyᵛ (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) (c : Unchangingᶠ F r) (t : Tmᵛ Γ (Pairsᵛ F [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) (c' : Unchanging ⌊ Pairsᵛ F ⌋ᵀ r) →
    ⌊ carryᴾ F r c t ⌋ᵗ ≡ transp ⌊ Pairsᵛ F ⌋ᵀ r c' ⌊ t ⌋ᵗ refl
  carryᴾ-syn F r c t c' = sym (transp-Σ (plain-family F) r c' (plain-unchanging {F = F} {r} c) ⌊ t ⌋ᵗ)

  carryᴾ-moved : {Γ Δ : Conᵛ} (F : Familyᵛ (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) (c : Unchangingᶠ F r) (t : Tmᵛ Γ (Pairsᵛ F [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) (σ : Subᵛ Δ Γ) →
    carryᴾ F r c t [ σ ]ᵛ refl ≡ω carryᴾ (F [ σ ↑Iᵛ ]ᶠ) (r [ ⌊ σ ⌋ˢ ]I) (moved-family {F = F} {r} c σ) (t [ σ ]ᵛ refl)
  carryᴾ-moved F r c t σ = pair-moved F r c t σ

  carryᴾ-reached : {Γ : Conᵛ} (F : Familyᵛ (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) (c : Unchangingᶠ F r) (t : Tmᵛ Γ (Pairsᵛ F [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) → r ≡ finish →
    (e : Pairsᵛ F [ ⟨ finish ⟩Iᵛ ]ᵛᵀ ≡ω Pairsᵛ F [ ⟨ start ⟩Iᵛ ]ᵛᵀ) → carryᴾ F r c t ≡ω t [ idᵛ ]ᵛ e
  carryᴾ-reached F r c t f e = pair-reached F r c t f e
