import Cubes.Decisions

module Valued.PairType (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Cubes.Base Variables
open import Cubes.Forms
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Pairs Variables
open import Valued.Moves Variables
open import Valued.Joins Variables
open import Valued.Families Variables
open import Valued.PairFamilies Variables
open import Valued.Cubes Variables
open import Valued.Operations Variables
open import Valued.Points Variables decisions
open import Valued.PairCarry Variables decisions
open import Valued.PairJoin Variables decisions
open import Valued.CompletedPairs Variables
open Complete-pair using (complete-pair; complete-pair-syn; complete-pair-reached)
open import Valued.Packing Variables
open import Valued.Kept Variables decisions
open import Valued.Packed Variables decisions

-- The type of pairs over a cube, with its operations
module _ (F : Familyᵛ (yoᵛ Ψ) i) where
  line-of : (ρ : (Φ +) ⇒ Ψ) → Familyᵛ (yoᵛ Φ ▷Iᵛ) i
  line-of {Φ = Φ} ρ = F [ onᵛ {yoᵛ Φ ▷Iᵛ} ρ ]ᶠ

  pair-operations : Operations (Pairsᵛ F)
  built pair-operations Φ ρ = pairs (⌊ type-of (domᵛ F) ⌋ᵀ [ ρ ]T) (⌊ type-of (codᵛ F) ⌋ᵀ [ ρ ↑ ]T)
  stays pair-operations = Same-lineᵛ F
  stays-shift pair-operations Φ ρ e Φ' δ k = transω (congω (_[ onᵛ {yoᵛ (Φ' +)} {Φ +} ((δ ∘ pI) ,I k) ]ᶠ) e) (symω (congω (_[ onᵛ {yoᵛ (Φ' +)} {Φ +} ((δ ∘ pI) ,I (k [ ⟨ start ⟩I ∘ pI ]I)) ]ᶠ) e))
  stays-const pair-operations Φ ρ = refl
  stays-type pair-operations Φ ρ e = congω Pairsᵛ e
  carriedᵒ pair-operations Φ ρ r h t = carryᴾ (line-of ρ) r (same-lines F ρ r h) t
  carried-syn pair-operations Φ ρ r h t c = carryᴾ-syn (line-of ρ) r (same-lines F ρ r h) t c
  carried-shift pair-operations Φ ρ r h t Φ' δ = carryᴾ-moved (line-of ρ) r (same-lines F ρ r h) t (onᵛ δ)
  carried-reached pair-operations Φ ρ r h t f e = carryᴾ-reached (line-of ρ) r (same-lines F ρ r h) t f e
  joinedᵒ pair-operations Φ ρ {r} {s} c u a b = joinᴾ (F [ onᵛ ρ ]ᶠ) {r} {s} c u a b
  joined-syn pair-operations Φ ρ {r} {s} c u a b b' = joinᴾ-syn (F [ onᵛ ρ ]ᶠ) {r} {s} c u a b b'
  joined-shift pair-operations Φ ρ {r} {s} c u a b Φ' δ b' = transω (joinᴾ-moved (F [ onᵛ ρ ]ᶠ) {r} {s} c u a b (onᵛ δ))
    (symω (joinᴾ-is (F [ onᵛ (ρ ∘ δ) ]ᶠ) {r [ δ ]I} {s [ δ ↑I ]I} (cong (_[ δ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (onᵛ δ ↑Iᵛ) ]ᵛ refl) (a [ onᵛ δ ]ᵛ refl) b'))
  joined-reached pair-operations Φ ρ {r} {s} c u a b f = joinᴾ-reached (F [ onᵛ ρ ]ᶠ) {r} {s} c u a b f
  completedᵒ pair-operations v Φ ρ K u = complete-pair v (F [ onᵛ ρ ]ᶠ) K u
  completed-syn pair-operations v Φ ρ K u = complete-pair-syn v (F [ onᵛ ρ ]ᶠ) K u
  completed-shift pair-operations v Φ ρ K u Φ' δ = complete-pair-moved v (F [ onᵛ ρ ]ᶠ) K u (onᵛ δ)
  completed-reached pair-operations v Φ ρ K u f = complete-pair-reached v (F [ onᵛ ρ ]ᶠ) K u f

-- The type of pairs, with its operations
opaque
  Σᴷ : Familyᵛ Γᵛ i → Kan Γᵛ i
  Σᴷ F = pack (packed (Pairsᵛ F) (λ Ψ σ → moves-from (pair-operations (F [ σ ]ᶠ))) (λ Ψ σ Φ ρ → refl) (λ Ψ σ Φ ρ → same-moving pair-operations))

  Σᴷ-[] : (F : Familyᵛ Γᵛ i) (σ : Subᵛ Δᵛ Γᵛ) → Σᴷ F [ σ ]ᴷᵛ ≡ω Σᴷ (F [ σ ]ᶠ)
  Σᴷ-[] F σ = refl

  Σᴷ-type : {F : Familyᵛ Γᵛ i} → type-of (Σᴷ F) ≡ω Pairsᵛ F
  Σᴷ-type = refl
  Σᴷ[] : {F : Familyᵛ Γᵛ i} {σ : Subᵛ Δᵛ Γᵛ} → Σᴷ F [ σ ]ᴷᵛ ≡ω Σᴷ (F [ σ ]ᶠ)
  Σᴷ[] = refl
{-# REWRITE Σᴷ-type Σᴷ[] #-}

-- Its operations over a cube are the ones it is given with.
opaque
  unfolding Σᴷ

  pair-moves-there : (F : Familyᵛ (yoᵛ Ψ) i) → movesᵛ (Σᴷ F) ≡ moves-from (pair-operations (F [ idᵛ ]ᶠ))
  pair-moves-there F = moves-pack _

pair-moves : (F : Familyᵛ (yoᵛ Ψ) i) → movesᵛ (Σᴷ F) ≡ moves-from (pair-operations F)
pair-moves F = same-there (family-id F) (pair-moves-there (F [ idᵛ ]ᶠ))
  where
  same-there : {F G : Familyᵛ (yoᵛ Ψ) i} → F ≡ω G → movesᵛ (Σᴷ F) ≡ moves-from (pair-operations F) → movesᵛ (Σᴷ G) ≡ moves-from (pair-operations G)
  same-there refl same = same
