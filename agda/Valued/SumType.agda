import Cubes.Decisions

module Valued.SumType (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Equality
open import Syntax.Contexts
open import Syntax.Sums
open import Cubes.SumMoves Variables decisions using (sum-type)
open import Valued.Contexts Variables
open import Valued.Moves Variables
open import Valued.Sums Variables

-- The type of sums, with how its elements move
opaque
  unfolding _[_]ᴷᵛ Sumᵛ

  Sumᴷ : Kan Γᵛ i → Kan Γᵛ i → Kan Γᵛ i
  Sumᴷ A B = both (Sum (Whole-kan.syn A) (Whole-kan.syn B)) (sum-type (Whole-kan.val A) (Whole-kan.val B))

  Sumᴷ-[] : (A B : Kan Γᵛ i) (σ : Subᵛ Δᵛ Γᵛ) → Sumᴷ A B [ σ ]ᴷᵛ ≡ω Sumᴷ (A [ σ ]ᴷᵛ) (B [ σ ]ᴷᵛ)
  Sumᴷ-[] A B σ = refl

  Sumᴷ-type : {A B : Kan Γᵛ i} → type-of (Sumᴷ A B) ≡ω Sumᵛ (type-of A) (type-of B)
  Sumᴷ-type = refl
  Sumᴷ[] : {A B : Kan Γᵛ i} {σ : Subᵛ Δᵛ Γᵛ} → Sumᴷ A B [ σ ]ᴷᵛ ≡ω Sumᴷ (A [ σ ]ᴷᵛ) (B [ σ ]ᴷᵛ)
  Sumᴷ[] = refl
{-# REWRITE Sumᴷ-type Sumᴷ[] #-}
