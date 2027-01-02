import Cubes.Decisions

module Valued.FunctionType (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Functions
open import Syntax.Kan
open import Cubes.Base Variables
open import Cubes.Forms
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Functions Variables
open import Valued.Moves Variables
open import Valued.Joins Variables
open import Valued.Families Variables
open import Valued.Cubes Variables
open import Valued.Operations Variables
open import Valued.Points Variables decisions
open import Valued.FunctionCarry Variables decisions
open import Valued.FunctionJoin Variables
open import Valued.CompletedFunctions Variables
open import Valued.Packing Variables
open import Valued.Kept Variables decisions
open import Valued.Packed Variables decisions

-- The type of functions over a cube, with its operations
module _ (F : Familyᵛ (yoᵛ Ψ) i) where
  line-of : (ρ : (Φ +) ⇒ Ψ) → Familyᵛ (yoᵛ Φ ▷Iᵛ) i
  line-of {Φ = Φ} ρ = F [ onᵛ {yoᵛ Φ ▷Iᵛ} ρ ]ᶠ

  function-operations : Operations (Functionsᵛ F)
  built function-operations Φ ρ = functions (⌊ type-of (domᵛ F) ⌋ᵀ [ ρ ]T) (⌊ type-of (codᵛ F) ⌋ᵀ [ ρ ↑ ]T)
  stays function-operations = Same-lineᵛ F
  stays-shift function-operations Φ ρ e Φ' δ k = transω (congω (_[ onᵛ {yoᵛ (Φ' +)} {Φ +} ((δ ∘ pI) ,I k) ]ᶠ) e) (symω (congω (_[ onᵛ {yoᵛ (Φ' +)} {Φ +} ((δ ∘ pI) ,I (k [ ⟨ start ⟩I ∘ pI ]I)) ]ᶠ) e))
  stays-const function-operations Φ ρ = refl
  stays-type function-operations Φ ρ e = congω Functionsᵛ e
  carriedᵒ function-operations Φ ρ r h t = carryᶠ (line-of ρ) r (same-lines F ρ r h) t
  carried-syn function-operations Φ ρ r h t c = carry-syn (line-of ρ) r (same-lines F ρ r h) t c
  carried-shift function-operations Φ ρ r h t Φ' δ = carry-moved (line-of ρ) r (same-lines F ρ r h) t (onᵛ δ)
  carried-reached function-operations Φ ρ r h t f e = carry-reached (line-of ρ) r (same-lines F ρ r h) t f e
  joinedᵒ function-operations Φ ρ {r} {s} c u a b = joinᶠ (F [ onᵛ ρ ]ᶠ) {r} {s} c u a b
  joined-syn function-operations Φ ρ {r} {s} c u a b b' = join-syn (F [ onᵛ ρ ]ᶠ) {r} {s} c u a b b'
  joined-shift function-operations Φ ρ {r} {s} c u a b Φ' δ b' = join-movedᶠ (F [ onᵛ ρ ]ᶠ) {r} {s} c u a b (onᵛ δ) b'
  joined-reached function-operations Φ ρ {r} {s} c u a b f = join-reachedᶠ (F [ onᵛ ρ ]ᶠ) {r} {s} c u a b f
  completedᵒ function-operations v Φ ρ K u = complete-function v (F [ onᵛ ρ ]ᶠ) K u
  completed-syn function-operations v Φ ρ K u = complete-function-syn v (F [ onᵛ ρ ]ᶠ) K u
  completed-shift function-operations v Φ ρ K u Φ' δ = complete-function-moved v (F [ onᵛ ρ ]ᶠ) K u (onᵛ δ)
  completed-reached function-operations v Φ ρ K u f = complete-function-reached v (F [ onᵛ ρ ]ᶠ) K u f

-- The type of functions, with its operations
opaque
  Πᴷ : Familyᵛ Γᵛ i → Kan Γᵛ i
  Πᴷ F = pack (packed (Functionsᵛ F) (λ Ψ σ → moves-from (function-operations (F [ σ ]ᶠ))) (λ Ψ σ Φ ρ → refl) (λ Ψ σ Φ ρ → same-moving function-operations))

  Πᴷ-[] : (F : Familyᵛ Γᵛ i) (σ : Subᵛ Δᵛ Γᵛ) → Πᴷ F [ σ ]ᴷᵛ ≡ω Πᴷ (F [ σ ]ᶠ)
  Πᴷ-[] F σ = refl

  Πᴷ-type : {F : Familyᵛ Γᵛ i} → type-of (Πᴷ F) ≡ω Functionsᵛ F
  Πᴷ-type = refl
  Πᴷ[] : {F : Familyᵛ Γᵛ i} {σ : Subᵛ Δᵛ Γᵛ} → Πᴷ F [ σ ]ᴷᵛ ≡ω Πᴷ (F [ σ ]ᶠ)
  Πᴷ[] = refl
{-# REWRITE Πᴷ-type Πᴷ[] #-}

-- Its operations over a cube are the ones it is given with.
opaque
  unfolding Πᴷ

  function-moves-there : (F : Familyᵛ (yoᵛ Ψ) i) → movesᵛ (Πᴷ F) ≡ moves-from (function-operations (F [ idᵛ ]ᶠ))
  function-moves-there F = moves-pack _

function-moves : (F : Familyᵛ (yoᵛ Ψ) i) → movesᵛ (Πᴷ F) ≡ moves-from (function-operations F)
function-moves F = same-there (family-id F) (function-moves-there (F [ idᵛ ]ᶠ))
  where
  same-there : {F G : Familyᵛ (yoᵛ Ψ) i} → F ≡ω G → movesᵛ (Πᴷ F) ≡ moves-from (function-operations F) → movesᵛ (Πᴷ G) ≡ moves-from (function-operations G)
  same-there refl same = same
