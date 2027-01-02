import Cubes.Decisions

module Valued.RaisedType (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Universes
open import Syntax.Kan
open import Syntax.RaisedOperations
open import Cubes.Base Variables
open import Cubes.Forms
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables
open import Valued.Completed Variables
open import Valued.Regions Variables
open import Valued.Cubes Variables
open import Valued.Operations Variables
open import Valued.Raised Variables
open import Valued.Lines Variables decisions
open import Valued.Packing Variables
open import Valued.Kept Variables decisions
open import Valued.Packed Variables decisions

downᵛ : (A : Tyᵛ Γᵛ i) → Tmᵛ Γᵛ (Upᵛ A) → Tmᵛ Γᵛ A
downᵛ A t = lowerᵛ {A = A} t refl refl

raise-same : {A B : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ B} {u : Tmᵛ Γᵛ A} (e : B ≡ω A) → t ≡ω u [ idᵛ ]ᵛ e → (e' : Upᵛ B ≡ω Upᵛ A) → raiseᵛ {A = B} t refl ≡ω raiseᵛ {A = A} u refl [ idᵛ ]ᵛ e'
raise-same refl refl e' = refl

module _ (A : Kan (yoᵛ Ψ) i) where
  private
    T : Tyᵛ (yoᵛ Ψ) i
    T = type-of A

    line : (ρ : (Φ +) ⇒ Ψ) → Kan (yoᵛ Φ ▷Iᵛ) i
    line {Φ = Φ} ρ = A [ onᵛ {yoᵛ Φ ▷Iᵛ} ρ ]ᴷᵛ

  raised-operations : Operations (Upᵛ T)
  built raised-operations Φ ρ = raised (⌊ T ⌋ᵀ [ ρ ]T)
  stays raised-operations = Same-typeᵛ A
  stays-shift raised-operations = same-type-shift A
  stays-const raised-operations Φ ρ = refl
  stays-type raised-operations Φ ρ e = congω (λ X → Upᵛ (type-of X)) e
  carriedᵒ raised-operations Φ ρ r h t = raiseᵛ {A = T [ onᵛ (ρ ∘ ⟨ finish ⟩I) ]ᵛᵀ} (transpᵛ (line ρ) r (same-type-lines A ρ r h) (downᵛ (T [ onᵛ (ρ ∘ ⟨ start ⟩I) ]ᵛᵀ) t) refl) refl
  carried-syn raised-operations Φ ρ r h t c = sym (transp-Up (⌊ T ⌋ᵀ [ ρ ]T) r c (syn-unchanging {A = line ρ} {r} (same-type-lines A ρ r h)) ⌊ t ⌋ᵗ)
  carried-shift raised-operations Φ ρ r h t Φ' δ = refl
  carried-reached raised-operations Φ ρ r h t f e = raise-same {u = downᵛ (T [ onᵛ (ρ ∘ ⟨ start ⟩I) ]ᵛᵀ) t} (unchangedᵛ {A = line ρ} {r} (same-type-lines A ρ r h) f) (transp-reachedᵛ {A = line ρ} {r} f) e
  joinedᵒ raised-operations Φ ρ {r} {s} c u a b = raiseᵛ {A = T [ onᵛ ρ ]ᵛᵀ}
    (compᵛ (A [ onᵛ ρ ]ᴷᵛ) {r} {s} c (downᵛ (T [ onᵛ (ρ ∘ pI ∘ pF) ]ᵛᵀ) u) (downᵛ (T [ onᵛ ρ ]ᵛᵀ) a) (congω (downᵛ (T [ onᵛ (ρ ∘ pF) ]ᵛᵀ)) b) refl) refl
  joined-syn raised-operations Φ ρ {r} {s} c u a b b' = sym (comp-Up (⌊ T ⌋ᵀ [ ρ ]T) {r} {s} c ⌊ u ⌋ᵗ ⌊ a ⌋ᵗ b')
  joined-shift raised-operations Φ ρ {r} {s} c u a b Φ' δ b' = refl
  joined-reached raised-operations Φ ρ {r} {s} c u a b f = congω (λ v → raiseᵛ {A = T [ onᵛ ρ ]ᵛᵀ} v refl) (comp-reachedᵛ {A = A [ onᵛ ρ ]ᴷᵛ} {r} {s} f)
  completedᵒ raised-operations v Φ ρ K u = raiseᵛ {A = T [ onᵛ ρ ]ᵛᵀ} (completeᵛ v (A [ onᵛ ρ ]ᴷᵛ) K (downᵛ (T [ onᵛ {yoᵛ Φ ▷Rᵛ K} ρ ]ᵛᵀ) u) refl) refl
  completed-syn raised-operations v Φ ρ K u = refl
  completed-shift raised-operations v Φ ρ K u Φ' δ = refl
  completed-reached raised-operations v Φ ρ K u f = congω (λ w → raiseᵛ {A = T [ onᵛ ρ ]ᵛᵀ} w refl) (complete-everywhere {v = v} {A [ onᵛ ρ ]ᴷᵛ} {K} {downᵛ (T [ onᵛ {yoᵛ Φ ▷Rᵛ K} ρ ]ᵛᵀ) u} f)

-- The raised type, with its operations
opaque
  Upᴷ : Kan Γᵛ i → Kan Γᵛ (suc i)
  Upᴷ A = pack (packed (Upᵛ (type-of A)) (λ Ψ σ → moves-from (raised-operations (A [ σ ]ᴷᵛ))) (λ Ψ σ Φ ρ → refl) (λ Ψ σ Φ ρ → same-moving raised-operations))

  Upᴷ-[] : (A : Kan Γᵛ i) (σ : Subᵛ Δᵛ Γᵛ) → Upᴷ A [ σ ]ᴷᵛ ≡ω Upᴷ (A [ σ ]ᴷᵛ)
  Upᴷ-[] A σ = refl

  Upᴷ-type : {A : Kan Γᵛ i} → type-of (Upᴷ A) ≡ω Upᵛ (type-of A)
  Upᴷ-type = refl
  Upᴷ[] : {A : Kan Γᵛ i} {σ : Subᵛ Δᵛ Γᵛ} → Upᴷ A [ σ ]ᴷᵛ ≡ω Upᴷ (A [ σ ]ᴷᵛ)
  Upᴷ[] = refl
{-# REWRITE Upᴷ-type Upᴷ[] #-}

-- Its operations over a cube are the ones it is given with.
opaque
  unfolding Upᴷ

  raised-moves : (A : Kan (yoᵛ Ψ) i) → movesᵛ (Upᴷ A) ≡ moves-from (raised-operations A)
  raised-moves A = moves-pack _
