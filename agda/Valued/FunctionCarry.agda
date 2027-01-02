import Cubes.Decisions

module Valued.FunctionCarry (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Functions
open import Syntax.Kan
open import Syntax.FunctionTransport
open import Cubes.Base Variables
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Functions Variables
open import Valued.Moves Variables
open import Valued.Families Variables
open import Valued.CarriedFunctions Variables decisions
open import Valued.FunctionLaws Variables decisions

carried-reachedᵛ : {Γ : Conᵛ} (F : Familyᵛ (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) (c : Unchangingᶠ F r) (t : Tmᵛ Γ (Πᵛ (type-of (domᵛ F)) (type-of (codᵛ F)) [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) → r ≡ finish →
  (e : Πᵛ (type-of (domᵛ F)) (type-of (codᵛ F)) [ ⟨ finish ⟩Iᵛ ]ᵛᵀ ≡ω Πᵛ (type-of (domᵛ F)) (type-of (codᵛ F)) [ ⟨ start ⟩Iᵛ ]ᵛᵀ) → Carry-functionᵛ.carried F r c t ≡ω t [ idᵛ ]ᵛ e
carried-reachedᵛ {i = i} {Γ} F r c t f e = from-constant {F} {r} (F [ ⟨ start ⟩Iᵛ ]ᶠ) (constant-family {F = F} {r} c f) f c t e
  where
  from-constant : {F : Familyᵛ (Γ ▷Iᵛ) i} {r : Int ⌊ Γ ⌋} (K : Familyᵛ Γ i) → F ≡ω K [ pIᵛ ]ᶠ → r ≡ finish → (c : Unchangingᶠ F r) (t : Tmᵛ Γ (Πᵛ (type-of (domᵛ F)) (type-of (codᵛ F)) [ ⟨ start ⟩Iᵛ ]ᵛᵀ))
    (e : Πᵛ (type-of (domᵛ F)) (type-of (codᵛ F)) [ ⟨ finish ⟩Iᵛ ]ᵛᵀ ≡ω Πᵛ (type-of (domᵛ F)) (type-of (codᵛ F)) [ ⟨ start ⟩Iᵛ ]ᵛᵀ) → Carry-functionᵛ.carried F r c t ≡ω t [ idᵛ ]ᵛ e
  from-constant K refl refl c t e = carried-constant K c t

Functionsᵛ : Familyᵛ Γᵛ i → Tyᵛ Γᵛ i
Functionsᵛ F = Πᵛ (type-of (domᵛ F)) (type-of (codᵛ F))

-- Carrying functions, known only by its laws
opaque
  carryᶠ : {Γ : Conᵛ} (F : Familyᵛ (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) → Unchangingᶠ F r → Tmᵛ Γ (Functionsᵛ F [ ⟨ start ⟩Iᵛ ]ᵛᵀ) → Tmᵛ Γ (Functionsᵛ F [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)
  carryᶠ F r c t = Carry-functionᵛ.carried F r c t

  carry-syn : {Γ : Conᵛ} (F : Familyᵛ (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) (c : Unchangingᶠ F r) (t : Tmᵛ Γ (Functionsᵛ F [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) (c' : Unchanging ⌊ Functionsᵛ F ⌋ᵀ r) →
    ⌊ carryᶠ F r c t ⌋ᵗ ≡ transp ⌊ Functionsᵛ F ⌋ᵀ r c' ⌊ t ⌋ᵗ refl
  carry-syn F r c t c' = sym (transp-Π (plain-family F) r c' (plain-unchanging {F = F} {r} c) ⌊ t ⌋ᵗ)

  carry-moved : {Γ Δ : Conᵛ} (F : Familyᵛ (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) (c : Unchangingᶠ F r) (t : Tmᵛ Γ (Functionsᵛ F [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) (σ : Subᵛ Δ Γ) →
    carryᶠ F r c t [ σ ]ᵛ refl ≡ω carryᶠ (F [ σ ↑Iᵛ ]ᶠ) (r [ ⌊ σ ⌋ˢ ]I) (moved-family {F = F} {r} c σ) (t [ σ ]ᵛ refl)
  carry-moved F r c t σ = carried-moved F r c t σ

  carry-reached : {Γ : Conᵛ} (F : Familyᵛ (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) (c : Unchangingᶠ F r) (t : Tmᵛ Γ (Functionsᵛ F [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) → r ≡ finish →
    (e : Functionsᵛ F [ ⟨ finish ⟩Iᵛ ]ᵛᵀ ≡ω Functionsᵛ F [ ⟨ start ⟩Iᵛ ]ᵛᵀ) → carryᶠ F r c t ≡ω t [ idᵛ ]ᵛ e
  carry-reached F r c t f e = carried-reachedᵛ F r c t f e
