open import Cubes.Decisions

module Valued.SmallTypes (decisions : Decisions) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.SmallOperations
open import Cubes.Base
open import Cubes.Forms
open import Valued.Contexts
open import Valued.Moves
open import Valued.Cubes
open import Valued.Operations
open import Valued.Small
open import Valued.JoinedSmall decisions
open import Valued.NumberType decisions using (Always)
open import Valued.Packing
open import Valued.Kept decisions
open import Valued.Packed decisions

unit-operations : Operations (Unitᵛ {yoᵛ Ψ})
built unit-operations Φ ρ = unit
stays unit-operations _ _ = Always
stays-shift unit-operations = _
stays-const unit-operations = _
stays-type unit-operations Φ ρ e = refl
carriedᵒ unit-operations Φ ρ r h t = t
carried-syn unit-operations Φ ρ r h t c = sym (transp-Unit r c ⌊ t ⌋ᵗ refl)
carried-shift unit-operations Φ ρ r h t Φ' δ = refl
carried-reached unit-operations Φ ρ r h t f e = refl
joinedᵒ unit-operations Φ ρ {r} {s} c u a b = joinᵁ {r = r} {s} c u a b
joined-syn unit-operations Φ ρ {r} {s} c u a b b' = joinᵁ-syn {r = r} {s} c u a b b'
joined-shift unit-operations Φ ρ {r} {s} c u a b Φ' δ b' = joinᵁ-moved {r = r} {s} c u a b (onᵛ δ)
joined-reached unit-operations Φ ρ {r} {s} c u a b f = joinᵁ-reached {r = r} {s} c u a b f

-- The unit type, with its operations
opaque
  Unitᴷ : Kan Γᵛ zero
  Unitᴷ = pack (packed Unitᵛ (λ Ψ σ → moves-from unit-operations) (λ Ψ σ Φ ρ → refl) (λ Ψ σ Φ ρ h → refl))

  Unitᴷ-[] : (σ : Subᵛ Δᵛ Γᵛ) → Unitᴷ [ σ ]ᴷᵛ ≡ω Unitᴷ
  Unitᴷ-[] σ = refl

  Unitᴷ-type : type-of (Unitᴷ {Γᵛ}) ≡ω Unitᵛ
  Unitᴷ-type = refl
  Unitᴷ[] : {σ : Subᵛ Δᵛ Γᵛ} → Unitᴷ [ σ ]ᴷᵛ ≡ω Unitᴷ
  Unitᴷ[] = refl
{-# REWRITE Unitᴷ-type Unitᴷ[] #-}

empty-operations : Operations (Emptyᵛ {yoᵛ Ψ})
built empty-operations Φ ρ = empty
stays empty-operations _ _ = Always
stays-shift empty-operations = _
stays-const empty-operations = _
stays-type empty-operations Φ ρ e = refl
carriedᵒ empty-operations Φ ρ r h t = t
carried-syn empty-operations Φ ρ r h t c = sym (transp-Empty r c ⌊ t ⌋ᵗ refl)
carried-shift empty-operations Φ ρ r h t Φ' δ = refl
carried-reached empty-operations Φ ρ r h t f e = refl
joinedᵒ empty-operations Φ ρ {r} {s} c u a b = joinᴱ {r = r} {s} c u a b
joined-syn empty-operations Φ ρ {r} {s} c u a b b' = joinᴱ-syn {r = r} {s} c u a b b'
joined-shift empty-operations Φ ρ {r} {s} c u a b Φ' δ b' = joinᴱ-moved {r = r} {s} c u a b (onᵛ δ)
joined-reached empty-operations Φ ρ {r} {s} c u a b f = joinᴱ-reached {r = r} {s} c u a b f

-- The empty type, with its operations
opaque
  Emptyᴷ : Kan Γᵛ zero
  Emptyᴷ = pack (packed Emptyᵛ (λ Ψ σ → moves-from empty-operations) (λ Ψ σ Φ ρ → refl) (λ Ψ σ Φ ρ h → refl))

  Emptyᴷ-[] : (σ : Subᵛ Δᵛ Γᵛ) → Emptyᴷ [ σ ]ᴷᵛ ≡ω Emptyᴷ
  Emptyᴷ-[] σ = refl

  Emptyᴷ-type : type-of (Emptyᴷ {Γᵛ}) ≡ω Emptyᵛ
  Emptyᴷ-type = refl
  Emptyᴷ[] : {σ : Subᵛ Δᵛ Γᵛ} → Emptyᴷ [ σ ]ᴷᵛ ≡ω Emptyᴷ
  Emptyᴷ[] = refl
{-# REWRITE Emptyᴷ-type Emptyᴷ[] #-}

-- Its operations over a cube are the ones it is given with.
opaque
  unfolding Unitᴷ

  unit-moves : movesᵛ (Unitᴷ {yoᵛ Ψ}) ≡ moves-from unit-operations
  unit-moves = moves-pack _

opaque
  unfolding Emptyᴷ

  empty-moves : movesᵛ (Emptyᴷ {yoᵛ Ψ}) ≡ moves-from empty-operations
  empty-moves = moves-pack _
