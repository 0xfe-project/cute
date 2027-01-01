open import Cubes.Decisions

module Valued.NumberType (decisions : Decisions) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.NumberOperations
open import Cubes.Base
open import Cubes.Forms
open import Valued.Contexts
open import Valued.Moves
open import Valued.Cubes
open import Valued.Operations
open import Valued.Numbers
open import Valued.JoinedNumbers decisions
open import Valued.Packing
open import Valued.Kept decisions
open import Valued.Packed decisions

-- Every line of a type that depends on nothing stays the same.
record Always : Prop where

number-operations : Operations (ℕᵛ {yoᵛ Ψ})
built number-operations Φ ρ = numbers
stays number-operations _ _ = Always
stays-shift number-operations = _
stays-const number-operations = _
stays-type number-operations Φ ρ e = refl
carriedᵒ number-operations Φ ρ r h t = t
carried-syn number-operations Φ ρ r h t c = sym (transp-ℕ r c ⌊ t ⌋ᵗ refl)
carried-shift number-operations Φ ρ r h t Φ' δ = refl
carried-reached number-operations Φ ρ r h t f e = refl
joinedᵒ number-operations Φ ρ {r} {s} c u a b = joinᴺ {r = r} {s} c u a b
joined-syn number-operations Φ ρ {r} {s} c u a b b' = joinᴺ-syn {r = r} {s} c u a b b'
joined-shift number-operations Φ ρ {r} {s} c u a b Φ' δ b' = joinᴺ-moved {r = r} {s} c u a b (onᵛ δ)
joined-reached number-operations Φ ρ {r} {s} c u a b f = joinᴺ-reached {r = r} {s} c u a b f

-- The type of numbers, with its operations
opaque
  ℕᴷ : Kan Γᵛ zero
  ℕᴷ = pack (packed ℕᵛ (λ Ψ σ → moves-from number-operations) (λ Ψ σ Φ ρ → refl) (λ Ψ σ Φ ρ h → refl))

  ℕᴷ-[] : (σ : Subᵛ Δᵛ Γᵛ) → ℕᴷ [ σ ]ᴷᵛ ≡ω ℕᴷ
  ℕᴷ-[] σ = refl

  ℕᴷ-type : type-of (ℕᴷ {Γᵛ}) ≡ω ℕᵛ
  ℕᴷ-type = refl
  ℕᴷ[] : {σ : Subᵛ Δᵛ Γᵛ} → ℕᴷ [ σ ]ᴷᵛ ≡ω ℕᴷ
  ℕᴷ[] = refl
{-# REWRITE ℕᴷ-type ℕᴷ[] #-}

-- Its operations over a cube are the ones it is given with.
opaque
  unfolding ℕᴷ

  number-moves : movesᵛ (ℕᴷ {yoᵛ Ψ}) ≡ moves-from number-operations
  number-moves = moves-pack _
