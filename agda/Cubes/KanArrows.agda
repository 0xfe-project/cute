module Cubes.KanArrows (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Functions
open import Syntax.Kan
open import Model.Sorts using (Σω; fst; snd; _,_; fstω)
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Cubes.Functions Variables
open import Cubes.Kan Variables
open import Cubes.KanTypes Variables

-- A cube as a context: every replacement is an element of it.
yo : (Ψ : Cube) → Conᴹ (cube Ψ)
yo Ψ = con (λ _ _ → ⊤ω) (λ _ _ _ _ _ → tt)

to-yo : {Γᴹ : Conᴹ Γ} {Ψ : Cube} {γ : Sub (cube Ψ) Γ} → Elem Γᴹ Ψ γ → Subᴹ (yo Ψ) Γᴹ γ
to (to-yo x) Φ ρ _ = at x Φ ρ
to-move (to-yo x) Φ ρ _ Φ' ρ' = at-move x Φ ρ Φ' ρ'

yo-self : {Ψ Φ : Cube} (ρ : Φ ⇒ Ψ) → Elem (yo Ψ) Φ ρ
yo-self ρ = elem (λ _ _ → tt) (λ _ _ _ _ → refl)

yo-map : {Ψ Φ : Cube} (ρ : Φ ⇒ Ψ) → Subᴹ (yo Φ) (yo Ψ) ρ
yo-map ρ = sub (λ _ _ _ → tt) (λ _ _ _ _ _ → refl)

-- A type that depends on another one, with what is said about both
record Familyᴷ (Γᴹ : Conᴹ Γ) (i : Nat) : Setω where
  constructor familyᴷ
  field
    {domain} : Ty Γ i
    domᴷ : Tyᴷ Γᴹ i domain
    {codomain} : Ty (Γ ▷ domain) i
    codᴷ : Tyᴷ (Γᴹ ▷ᴹ raw domᴷ) i codomain
open Familyᴷ public

plain : {Γᴹ : Conᴹ Γ} → Familyᴷ Γᴹ i → Family Γ i
plain F = family (domain F) (codomain F)

_[_]²ᴷ : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} → Familyᴷ Γᴹ i → {σ : Sub Δ Γ} → Subᴹ Δᴹ Γᴹ σ → Familyᴷ Δᴹ i
F [ σᴹ ]²ᴷ = familyᴷ (domᴷ F [ σᴹ ]ᴷ) (codᴷ F [ up (raw (domᴷ F)) σᴹ refl ]ᴷ)

[∘]²ᴷ : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {Θᴹ : Conᴹ Θ} (F : Familyᴷ Γᴹ i) {σ : Sub Δ Γ} (σᴹ : Subᴹ Δᴹ Γᴹ σ) {δ : Sub Θ Δ} (δᴹ : Subᴹ Θᴹ Δᴹ δ) →
  F [ σᴹ ]²ᴷ [ δᴹ ]²ᴷ ≡ω F [ σᴹ ∘ᴹ δᴹ ]²ᴷ
[∘]²ᴷ F σᴹ δᴹ = refl

-- The type of functions of a family over a cube
arrow : {Ψ : Cube} (F : Familyᴷ (yo Ψ) i) → Local Ψ i (Π (domain F) (codomain F))
arrow F = here (Πᶜ (raw (domᴷ F)) (raw (codᴷ F))) (yo-self id)

module _ {Ψ : Cube} (F : Familyᴷ (yo Ψ) i) where
  Same-line : ∀ Φ → (Φ +) ⇒ Ψ → Prop
  Same-line Φ ρ = F [ yo-map ρ ]²ᴷ ≡ω F [ yo-map (ρ ∘ ⟨ start ⟩I ∘ pI) ]²ᴷ
