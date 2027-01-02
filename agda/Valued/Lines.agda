import Cubes.Decisions

module Valued.Lines (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Terms.EndsCovered Variables decisions using (unchanging-type)
open import Cubes.Base Variables
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Cubes Variables
open import Valued.Points Variables decisions

-- A line of types stays the same where r is reached if it does so over every cube.
Same-typeᵛ : Kan (yoᵛ Ψ) i → ∀ Φ → (Φ +) ⇒ Ψ → Prop
Same-typeᵛ A Φ ρ = A [ onᵛ {yoᵛ (Φ +)} ρ ]ᴷᵛ ≡ω A [ onᵛ {yoᵛ (Φ +)} (ρ ∘ ⟨ start ⟩I ∘ pI) ]ᴷᵛ

same-kinds : {A B : Kan Γᵛ i} → A ≡ω B → ⌊ type-of A ⌋ᵀ ≡ ⌊ type-of B ⌋ᵀ
same-kinds refl = refl

same-type-shift : (A : Kan (yoᵛ Ψ) i) → ∀ Φ ρ → Same-typeᵛ A Φ ρ → ∀ Φ' (δ : Φ' ⇒ Φ) (k : Int (cube (Φ' +))) → Same-typeᵛ A Φ' (ρ ∘ ((δ ∘ pI) ,I k))
same-type-shift A Φ ρ e Φ' δ k = transω (congω (_[ onᵛ {yoᵛ (Φ' +)} {Φ +} ((δ ∘ pI) ,I k) ]ᴷᵛ) e) (symω (congω (_[ onᵛ {yoᵛ (Φ' +)} {Φ +} ((δ ∘ pI) ,I (k [ ⟨ start ⟩I ∘ pI ]I)) ]ᴷᵛ) e))

same-type-lines : (A : Kan (yoᵛ Ψ) i) (ρ : (Φ +) ⇒ Ψ) (r : Int (cube Φ)) → (∀ Φ' (δ : Φ' ⇒ Φ) → r [ δ ]I ≡ finish → Same-typeᵛ A Φ' (ρ ∘ (δ ↑I))) →
  Unchangingᵛ (A [ onᵛ {yoᵛ Φ ▷Iᵛ} ρ ]ᴷᵛ) r
same-type-lines {Φ = Φ} A ρ r h = kans-equal
  (unchanging-type Φ r (⌊ type-of A ⌋ᵀ [ ρ ]T) λ Φ' δ f → same-kinds {A = A [ onᵛ {yoᵛ (Φ' +)} (ρ ∘ (δ ↑I)) ]ᴷᵛ} {A [ onᵛ {yoᵛ (Φ' +)} (ρ ∘ (δ ↑I) ∘ ⟨ start ⟩I ∘ pI) ]ᴷᵛ} (h Φ' δ f))
  λ Φ' γ x → congω (_[ onᵛ {yoᵛ Φ'} {Φ' +} ⟨ qI [ γ ]I ⟩I ]ᴷᵛ) (h Φ' (pF ∘ pI ∘ γ) (cong (_[ pI ∘ γ ]I) on-face))
