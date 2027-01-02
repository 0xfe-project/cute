module Valued.Raised (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Universes
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Cubes.Universes Variables using (Upᶜ; raiseᶜ; lowerᶜ)
open import Valued.Contexts Variables

opaque
  unfolding pᵛ

  Upᵛ : Tyᵛ Γᵛ i → Tyᵛ Γᵛ (suc i)
  Upᵛ A = both (Up (Whole-ty.syn A)) (Upᶜ (Whole-ty.val A))

  syn-Up : {A : Tyᵛ Γᵛ i} → ⌊ Upᵛ A ⌋ᵀ ≡ Up ⌊ A ⌋ᵀ
  syn-Up = refl
  Up[]ᵛ : {A : Tyᵛ Γᵛ i} {σ : Subᵛ Δᵛ Γᵛ} → Upᵛ A [ σ ]ᵛᵀ ≡ω Upᵛ (A [ σ ]ᵛᵀ)
  Up[]ᵛ = refl
{-# REWRITE syn-Up Up[]ᵛ #-}

opaque
  unfolding Upᵛ

  raiseᵛ : {A : Tyᵛ Γᵛ i} {X : Tyᵛ Γᵛ (suc i)} → Tmᵛ Γᵛ A → X ≡ω Upᵛ A → Tmᵛ Γᵛ X
  raiseᵛ {A = A} {X} t e = both (raise {A = Whole-ty.syn A} (Whole-tm.syn t) (same-types e))
    (retype {Aᴹ = Upᶜ (Whole-ty.val A)} {Whole-ty.val X} (is-type e) (raiseᶜ {Aᴹ = Whole-ty.val A} (Whole-tm.val t)))

  lowerᵛ : {A D : Tyᵛ Γᵛ i} {X : Tyᵛ Γᵛ (suc i)} → Tmᵛ Γᵛ X → X ≡ω Upᵛ A → D ≡ω A → Tmᵛ Γᵛ D
  lowerᵛ {A = A} {D} {X} t e d = both (lower {A = Whole-ty.syn A} (Whole-tm.syn t) (same-types e) (same-types d))
    (lowerᶜ {Aᴹ = Whole-ty.val A} {Dᴹ = Whole-ty.val D} {Xᴹ = Whole-ty.val X} (Whole-tm.val t) (is-type e) (is-type d))

  syn-raise : {A : Tyᵛ Γᵛ i} {X : Tyᵛ Γᵛ (suc i)} {t : Tmᵛ Γᵛ A} {e : X ≡ω Upᵛ A} → ⌊ raiseᵛ {A = A} t e ⌋ᵗ ≡ raise {A = ⌊ A ⌋ᵀ} ⌊ t ⌋ᵗ (same-types e)
  syn-raise = refl
  syn-lower : {A D : Tyᵛ Γᵛ i} {X : Tyᵛ Γᵛ (suc i)} {t : Tmᵛ Γᵛ X} {e : X ≡ω Upᵛ A} {d : D ≡ω A} → ⌊ lowerᵛ {A = A} t e d ⌋ᵗ ≡ lower {A = ⌊ A ⌋ᵀ} ⌊ t ⌋ᵗ (same-types e) (same-types d)
  syn-lower = refl
  raise[]ᵛ : {A : Tyᵛ Γᵛ i} {X : Tyᵛ Γᵛ (suc i)} {t : Tmᵛ Γᵛ A} {e : X ≡ω Upᵛ A} {σ : Subᵛ Δᵛ Γᵛ} {Y : Tyᵛ Δᵛ (suc i)} {e' : Y ≡ω X [ σ ]ᵛᵀ} →
    raiseᵛ {A = A} t e [ σ ]ᵛ e' ≡ω raiseᵛ {A = A [ σ ]ᵛᵀ} (t [ σ ]ᵛ refl) (type-at σ e' e)
  raise[]ᵛ {e = refl} {e' = refl} = refl
  lower[]ᵛ : {A D : Tyᵛ Γᵛ i} {X : Tyᵛ Γᵛ (suc i)} {t : Tmᵛ Γᵛ X} {e : X ≡ω Upᵛ A} {d : D ≡ω A} {σ : Subᵛ Δᵛ Γᵛ} {Y : Tyᵛ Δᵛ i} {e' : Y ≡ω D [ σ ]ᵛᵀ} →
    lowerᵛ {A = A} t e d [ σ ]ᵛ e' ≡ω lowerᵛ {A = A [ σ ]ᵛᵀ} (t [ σ ]ᵛ refl) (type-at σ refl e) (type-at σ e' d)
  lower[]ᵛ {e = refl} {d = refl} {e' = refl} = refl
  lower-raiseᵛ : {A D : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ A} {X : Tyᵛ Γᵛ (suc i)} {e e' : X ≡ω Upᵛ A} {d : D ≡ω A} → lowerᵛ {A = A} (raiseᵛ {A = A} t e) e' d ≡ω t [ idᵛ ]ᵛ d
  lower-raiseᵛ {e = refl} {d = refl} = refl
  raise-lowerᵛ : {A : Tyᵛ Γᵛ i} {X Y : Tyᵛ Γᵛ (suc i)} {t : Tmᵛ Γᵛ X} {e : X ≡ω Upᵛ A} {d : A ≡ω A} {e' : Y ≡ω Upᵛ A} → raiseᵛ {A = A} (lowerᵛ {A = A} t e d) e' ≡ω t [ idᵛ ]ᵛ transω e' (symω e)
  raise-lowerᵛ {e = refl} {e' = refl} = refl
{-# REWRITE syn-raise syn-lower raise[]ᵛ lower[]ᵛ lower-raiseᵛ raise-lowerᵛ #-}
