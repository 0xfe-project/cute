module Valued.Marked (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Marked
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Cubes.Marked Variables using (Markedᶜ; markᶜ; unmarkᶜ)
open import Valued.Contexts Variables

private variable
  m : Nat

opaque
  unfolding pᵛ

  Markedᵛ : Nat → Tyᵛ Γᵛ i → Tyᵛ Γᵛ i
  Markedᵛ m A = both (Marked m (Whole-ty.syn A)) (Markedᶜ m (Whole-ty.val A))

  syn-Marked : {A : Tyᵛ Γᵛ i} → ⌊ Markedᵛ m A ⌋ᵀ ≡ Marked m ⌊ A ⌋ᵀ
  syn-Marked = refl
  Marked[]ᵛ : {A : Tyᵛ Γᵛ i} {σ : Subᵛ Δᵛ Γᵛ} → Markedᵛ m A [ σ ]ᵛᵀ ≡ω Markedᵛ m (A [ σ ]ᵛᵀ)
  Marked[]ᵛ = refl
{-# REWRITE syn-Marked Marked[]ᵛ #-}

opaque
  unfolding Markedᵛ

  markᵛ : {A : Tyᵛ Γᵛ i} {X : Tyᵛ Γᵛ i} → Tmᵛ Γᵛ A → X ≡ω Markedᵛ m A → Tmᵛ Γᵛ X
  markᵛ {A = A} {X} t e = both (mark {A = Whole-ty.syn A} (Whole-tm.syn t) (same-types e))
    (retype {Aᴹ = Markedᶜ _ (Whole-ty.val A)} {Whole-ty.val X} (is-type e) (markᶜ {Aᴹ = Whole-ty.val A} (Whole-tm.val t)))

  unmarkᵛ : {A D : Tyᵛ Γᵛ i} {X : Tyᵛ Γᵛ i} → Tmᵛ Γᵛ X → X ≡ω Markedᵛ m A → D ≡ω A → Tmᵛ Γᵛ D
  unmarkᵛ {A = A} {D} {X} t e d = both (unmark {A = Whole-ty.syn A} (Whole-tm.syn t) (same-types e) (same-types d))
    (unmarkᶜ {Aᴹ = Whole-ty.val A} {Dᴹ = Whole-ty.val D} {Xᴹ = Whole-ty.val X} (Whole-tm.val t) (is-type e) (is-type d))

  syn-mark : {A : Tyᵛ Γᵛ i} {X : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ A} {e : X ≡ω Markedᵛ m A} → ⌊ markᵛ {A = A} t e ⌋ᵗ ≡ mark {A = ⌊ A ⌋ᵀ} ⌊ t ⌋ᵗ (same-types e)
  syn-mark = refl
  syn-unmark : {A D : Tyᵛ Γᵛ i} {X : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ X} {e : X ≡ω Markedᵛ m A} {d : D ≡ω A} → ⌊ unmarkᵛ {A = A} t e d ⌋ᵗ ≡ unmark {A = ⌊ A ⌋ᵀ} ⌊ t ⌋ᵗ (same-types e) (same-types d)
  syn-unmark = refl
  mark[]ᵛ : {A : Tyᵛ Γᵛ i} {X : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ A} {e : X ≡ω Markedᵛ m A} {σ : Subᵛ Δᵛ Γᵛ} {Y : Tyᵛ Δᵛ i} {e' : Y ≡ω X [ σ ]ᵛᵀ} →
    markᵛ {A = A} t e [ σ ]ᵛ e' ≡ω markᵛ {A = A [ σ ]ᵛᵀ} (t [ σ ]ᵛ refl) (type-at σ e' e)
  mark[]ᵛ {e = refl} {e' = refl} = refl
  unmark[]ᵛ : {A D : Tyᵛ Γᵛ i} {X : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ X} {e : X ≡ω Markedᵛ m A} {d : D ≡ω A} {σ : Subᵛ Δᵛ Γᵛ} {Y : Tyᵛ Δᵛ i} {e' : Y ≡ω D [ σ ]ᵛᵀ} →
    unmarkᵛ {A = A} t e d [ σ ]ᵛ e' ≡ω unmarkᵛ {A = A [ σ ]ᵛᵀ} (t [ σ ]ᵛ refl) (type-at σ refl e) (type-at σ e' d)
  unmark[]ᵛ {e = refl} {d = refl} {e' = refl} = refl
  unmark-markᵛ : {A D : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ A} {X : Tyᵛ Γᵛ i} {e e' : X ≡ω Markedᵛ m A} {d : D ≡ω A} → unmarkᵛ {A = A} (markᵛ {A = A} t e) e' d ≡ω t [ idᵛ ]ᵛ d
  unmark-markᵛ {e = refl} {d = refl} = refl
  mark-unmarkᵛ : {A : Tyᵛ Γᵛ i} {X Y : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ X} {e : X ≡ω Markedᵛ m A} {d : A ≡ω A} {e' : Y ≡ω Markedᵛ m A} → markᵛ {A = A} (unmarkᵛ {A = A} t e d) e' ≡ω t [ idᵛ ]ᵛ transω e' (symω e)
  mark-unmarkᵛ {e = refl} {e' = refl} = refl
{-# REWRITE syn-mark syn-unmark mark[]ᵛ unmark[]ᵛ unmark-markᵛ mark-unmarkᵛ #-}
