module Valued.Packing (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Cubes.Kan Variables
open import Cubes.KanTypes Variables
open import Cubes.KanArrows Variables using (yo; yo-self; to-yo)
open import Valued.Contexts Variables
open import Valued.Moves Variables
open import Valued.Cubes Variables

-- A type with operations over every cube in its context
record Packed (Γ : Conᵛ) (i : Nat) : Setω where
  constructor packed
  field
    kind-of : Tyᵛ Γ i
    operate : ∀ Ψ (σ : Subᵛ (yoᵛ Ψ) Γ) → Moves (saysᵛ (kind-of [ σ ]ᵛᵀ))
    operate-shift : ∀ Ψ (σ : Subᵛ (yoᵛ Ψ) Γ) Φ (ρ : Φ ⇒ Ψ) → operate Ψ σ ∥ᴷ ρ ≡ operate Φ (σ ∘ᵛ onᵛ ρ)
    operate-keeps : ∀ Ψ (σ : Subᵛ (yoᵛ Ψ) Γ) → Keeps (operate Ψ σ)
open Packed public

opaque
  unfolding saysᵛ _[_]ᴷᵛ

  pack : Packed Γᵛ i → Kan Γᵛ i
  pack P = both (Whole-ty.syn (kind-of P)) (ty (Whole-ty.val (kind-of P)) (λ Ψ γ x → operate P Ψ (both γ (to-yo x))) (λ Ψ γ x Φ ρ → operate-shift P Ψ (both γ (to-yo x)) Φ ρ) (λ Ψ γ x → operate-keeps P Ψ (both γ (to-yo x))))

  type-pack : {P : Packed Γᵛ i} → type-of (pack P) ≡ω kind-of P
  type-pack = refl
  pack-[] : {P : Packed Γᵛ i} {σ : Subᵛ Δᵛ Γᵛ} → pack P [ σ ]ᴷᵛ ≡ω pack (packed (kind-of P [ σ ]ᵛᵀ) (λ Ψ δ → operate P Ψ (σ ∘ᵛ δ)) (λ Ψ δ Φ ρ → operate-shift P Ψ (σ ∘ᵛ δ) Φ ρ) (λ Ψ δ → operate-keeps P Ψ (σ ∘ᵛ δ)))
  pack-[] = refl
{-# REWRITE type-pack pack-[] #-}
