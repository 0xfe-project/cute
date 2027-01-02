import Cubes.Decisions

module Valued.NumberType (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Equality
open import Syntax.Contexts
open import Syntax.Numbers
open import Cubes.NumberMoves Variables decisions using (number-type)
open import Valued.Contexts Variables
open import Valued.Moves Variables
open import Valued.Numbers Variables

-- The type of numbers, with how its elements move
opaque
  unfolding _[_]ᴷᵛ ℕᵛ

  ℕᴷ : Kan Γᵛ zero
  ℕᴷ = both ℕ number-type

  ℕᴷ-[] : (σ : Subᵛ Δᵛ Γᵛ) → ℕᴷ [ σ ]ᴷᵛ ≡ω ℕᴷ
  ℕᴷ-[] σ = refl

  ℕᴷ-type : type-of (ℕᴷ {Γᵛ}) ≡ω ℕᵛ
  ℕᴷ-type = refl
  ℕᴷ[] : {σ : Subᵛ Δᵛ Γᵛ} → ℕᴷ [ σ ]ᴷᵛ ≡ω ℕᴷ
  ℕᴷ[] = refl
{-# REWRITE ℕᴷ-type ℕᴷ[] #-}
