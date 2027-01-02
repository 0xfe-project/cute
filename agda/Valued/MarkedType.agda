import Cubes.Decisions

module Valued.MarkedType (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Marked
open import Syntax.Kan
open import Syntax.MarkedOperations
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
open import Valued.Marked Variables
open import Valued.Lines Variables decisions
open import Valued.Packing Variables
open import Valued.Kept Variables decisions
open import Valued.Packed Variables decisions

private variable
  m : Nat

unmarkedᵛ : (A : Tyᵛ Γᵛ i) → Tmᵛ Γᵛ (Markedᵛ m A) → Tmᵛ Γᵛ A
unmarkedᵛ A t = unmarkᵛ {A = A} t refl refl

mark-same : {A B : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ B} {u : Tmᵛ Γᵛ A} (e : B ≡ω A) → t ≡ω u [ idᵛ ]ᵛ e → (e' : Markedᵛ m B ≡ω Markedᵛ m A) → markᵛ {A = B} t refl ≡ω markᵛ {A = A} u refl [ idᵛ ]ᵛ e'
mark-same refl refl e' = refl

module _ (m : Nat) (A : Kan (yoᵛ Ψ) i) where
  private
    T : Tyᵛ (yoᵛ Ψ) i
    T = type-of A

    line : (ρ : (Φ +) ⇒ Ψ) → Kan (yoᵛ Φ ▷Iᵛ) i
    line {Φ = Φ} ρ = A [ onᵛ {yoᵛ Φ ▷Iᵛ} ρ ]ᴷᵛ

  marked-operations : Operations (Markedᵛ m T)
  built marked-operations Φ ρ = marked m (⌊ T ⌋ᵀ [ ρ ]T)
  stays marked-operations = Same-typeᵛ A
  stays-shift marked-operations = same-type-shift A
  stays-const marked-operations Φ ρ = refl
  stays-type marked-operations Φ ρ e = congω (λ X → Markedᵛ m (type-of X)) e
  carriedᵒ marked-operations Φ ρ r h t = markᵛ {A = T [ onᵛ (ρ ∘ ⟨ finish ⟩I) ]ᵛᵀ} (transpᵛ (line ρ) r (same-type-lines A ρ r h) (unmarkedᵛ (T [ onᵛ (ρ ∘ ⟨ start ⟩I) ]ᵛᵀ) t) refl) refl
  carried-syn marked-operations Φ ρ r h t c = sym (transp-Marked (⌊ T ⌋ᵀ [ ρ ]T) r c (syn-unchanging {A = line ρ} {r} (same-type-lines A ρ r h)) ⌊ t ⌋ᵗ)
  carried-shift marked-operations Φ ρ r h t Φ' δ = refl
  carried-reached marked-operations Φ ρ r h t f e = mark-same {u = unmarkedᵛ (T [ onᵛ (ρ ∘ ⟨ start ⟩I) ]ᵛᵀ) t} (unchangedᵛ {A = line ρ} {r} (same-type-lines A ρ r h) f) (transp-reachedᵛ {A = line ρ} {r} f) e
  joinedᵒ marked-operations Φ ρ {r} {s} c u a b = markᵛ {A = T [ onᵛ ρ ]ᵛᵀ}
    (compᵛ (A [ onᵛ ρ ]ᴷᵛ) {r} {s} c (unmarkedᵛ (T [ onᵛ (ρ ∘ pI ∘ pF) ]ᵛᵀ) u) (unmarkedᵛ (T [ onᵛ ρ ]ᵛᵀ) a) (congω (unmarkedᵛ (T [ onᵛ (ρ ∘ pF) ]ᵛᵀ)) b) refl) refl
  joined-syn marked-operations Φ ρ {r} {s} c u a b b' = sym (comp-Marked (⌊ T ⌋ᵀ [ ρ ]T) {r} {s} c ⌊ u ⌋ᵗ ⌊ a ⌋ᵗ b')
  joined-shift marked-operations Φ ρ {r} {s} c u a b Φ' δ b' = refl
  joined-reached marked-operations Φ ρ {r} {s} c u a b f = congω (λ v → markᵛ {A = T [ onᵛ ρ ]ᵛᵀ} v refl) (comp-reachedᵛ {A = A [ onᵛ ρ ]ᴷᵛ} {r} {s} f)
  completedᵒ marked-operations v Φ ρ K u = markᵛ {A = T [ onᵛ ρ ]ᵛᵀ} (completeᵛ v (A [ onᵛ ρ ]ᴷᵛ) K (unmarkedᵛ (T [ onᵛ {yoᵛ Φ ▷Rᵛ K} ρ ]ᵛᵀ) u) refl) refl
  completed-syn marked-operations v Φ ρ K u = refl
  completed-shift marked-operations v Φ ρ K u Φ' δ = refl
  completed-reached marked-operations v Φ ρ K u f = congω (λ w → markᵛ {A = T [ onᵛ ρ ]ᵛᵀ} w refl) (complete-everywhere {v = v} {A [ onᵛ ρ ]ᴷᵛ} {K} {unmarkedᵛ (T [ onᵛ {yoᵛ Φ ▷Rᵛ K} ρ ]ᵛᵀ) u} f)

-- The marked type, with its operations
opaque
  Markedᴷ : Nat → Kan Γᵛ i → Kan Γᵛ i
  Markedᴷ m A = pack (packed (Markedᵛ m (type-of A)) (λ Ψ σ → moves-from (marked-operations m (A [ σ ]ᴷᵛ))) (λ Ψ σ Φ ρ → refl) (λ Ψ σ Φ ρ → same-moving (marked-operations m)))

  Markedᴷ-[] : (A : Kan Γᵛ i) (σ : Subᵛ Δᵛ Γᵛ) → Markedᴷ m A [ σ ]ᴷᵛ ≡ω Markedᴷ m (A [ σ ]ᴷᵛ)
  Markedᴷ-[] A σ = refl

  Markedᴷ-type : {A : Kan Γᵛ i} → type-of (Markedᴷ m A) ≡ω Markedᵛ m (type-of A)
  Markedᴷ-type = refl
  Markedᴷ[] : {A : Kan Γᵛ i} {σ : Subᵛ Δᵛ Γᵛ} → Markedᴷ m A [ σ ]ᴷᵛ ≡ω Markedᴷ m (A [ σ ]ᴷᵛ)
  Markedᴷ[] = refl
{-# REWRITE Markedᴷ-type Markedᴷ[] #-}

-- Its operations over a cube are the ones it is given with.
opaque
  unfolding Markedᴷ

  marked-moves : (A : Kan (yoᵛ Ψ) i) → movesᵛ (Markedᴷ m A) ≡ moves-from (marked-operations m A)
  marked-moves A = moves-pack _
