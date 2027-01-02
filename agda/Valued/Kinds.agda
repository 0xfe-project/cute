module Valued.Kinds (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Cubes.Base Variables hiding (says)
open import Valued.Contexts Variables
open import Valued.Cubes Variables
open import Valued.Described Variables

same-kindᵛ : {A B : Tyᵛ Γᵛ i} → A ≡ω B → ⌊ A ⌋ᵀ ≡ ⌊ B ⌋ᵀ
same-kindᵛ refl = refl

same-holds : {A B : Tyᵛ (yoᵛ Ψ) i} → A ≡ω B → (e : ⌊ A ⌋ᵀ ≡ ⌊ B ⌋ᵀ) (t : Tm (cube Ψ) ⌊ A ⌋ᵀ) → Holdsᵛ A t ≡ Holdsᵛ B (t [ id ] sym e)
same-holds refl e t = refl

same-shift : {A B : Tyᵛ (yoᵛ Ψ) i} → A ≡ω B → (e : ⌊ A ⌋ᵀ ≡ ⌊ B ⌋ᵀ) (t : Tm (cube Ψ) ⌊ A ⌋ᵀ) (v : Holdsᵛ A t) (δ : Φ ⇒ Ψ)
  (h : Holdsᵛ A t ≡ Holdsᵛ B (t [ id ] sym e)) (k : Holdsᵛ (A [ onᵛ δ ]ᵛᵀ) (t [ δ ] refl) ≡ Holdsᵛ (B [ onᵛ δ ]ᵛᵀ) (t [ δ ] sym (cong (_[ δ ]T) e))) →
  carry₀ (λ X _ → X) (shiftᵛ A t v δ) k ≡ shiftᵛ B (t [ id ] sym e) (carry₀ (λ X _ → X) v h) δ
same-shift refl e t v δ h k = refl

-- Types are equal if they are equal as terms of the language and over every cube.
types-equalᵛ : {A B : Tyᵛ Γᵛ i} → ⌊ A ⌋ᵀ ≡ ⌊ B ⌋ᵀ → (∀ Ψ (σ : Subᵛ (yoᵛ Ψ) Γᵛ) → A [ σ ]ᵛᵀ ≡ω B [ σ ]ᵛᵀ) → A ≡ω B
types-equalᵛ {A = A} {B} e h = transω (described-again {A = A}) (transω (describe-same e (λ Ψ σ → Holdsᵛ (A [ σ ]ᵛᵀ)) (λ Ψ σ → Holdsᵛ (B [ σ ]ᵛᵀ))
    (λ Ψ σ t v Φ δ → shiftᵛ (A [ σ ]ᵛᵀ) t v δ) (λ Ψ σ t v Φ δ → shiftᵛ (B [ σ ]ᵛᵀ) t v δ)
    (λ Ψ σ t → same-holds (h Ψ σ) (cong (_[ ⌊ σ ⌋ˢ ]T) e) t)
    (λ Ψ σ t v Φ δ → same-shift (h Ψ σ) (cong (_[ ⌊ σ ⌋ˢ ]T) e) t v δ (same-holds (h Ψ σ) (cong (_[ ⌊ σ ⌋ˢ ]T) e) t) (same-holds (h Φ (σ ∘ᵛ onᵛ δ)) (cong (_[ ⌊ σ ⌋ˢ ∘ δ ]T) e) (t [ δ ] refl))))
  (symω (described-again {A = B})))
