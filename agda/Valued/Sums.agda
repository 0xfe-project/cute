module Valued.Sums (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Sums
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Cubes.Sums Variables using (Sumᶜ; inlᶜ; inrᶜ)
open import Valued.Contexts Variables

opaque
  unfolding pᵛ

  Sumᵛ : Tyᵛ Γᵛ i → Tyᵛ Γᵛ i → Tyᵛ Γᵛ i
  Sumᵛ A B = both (Sum (Whole-ty.syn A) (Whole-ty.syn B)) (Sumᶜ (Whole-ty.val A) (Whole-ty.val B))

  syn-Sum : {A B : Tyᵛ Γᵛ i} → ⌊ Sumᵛ A B ⌋ᵀ ≡ Sum ⌊ A ⌋ᵀ ⌊ B ⌋ᵀ
  syn-Sum = refl
  Sum[]ᵛ : {A B : Tyᵛ Γᵛ i} {σ : Subᵛ Δᵛ Γᵛ} → Sumᵛ A B [ σ ]ᵛᵀ ≡ω Sumᵛ (A [ σ ]ᵛᵀ) (B [ σ ]ᵛᵀ)
  Sum[]ᵛ = refl
{-# REWRITE syn-Sum Sum[]ᵛ #-}

opaque
  unfolding Sumᵛ

  inlᵛ : {A B C : Tyᵛ Γᵛ i} → Tmᵛ Γᵛ A → C ≡ω Sumᵛ A B → Tmᵛ Γᵛ C
  inlᵛ {A = A} {B} {C} t e = both (inl {A = Whole-ty.syn A} {Whole-ty.syn B} (Whole-tm.syn t) (same-types e))
    (retype {Aᴹ = Sumᶜ (Whole-ty.val A) (Whole-ty.val B)} {Whole-ty.val C} (is-type e) (inlᶜ {Aᴹ = Whole-ty.val A} {Whole-ty.val B} (Whole-tm.val t)))

  syn-inl : {A B C : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ A} {e : C ≡ω Sumᵛ A B} → ⌊ inlᵛ {A = A} {B} t e ⌋ᵗ ≡ inl {A = ⌊ A ⌋ᵀ} {⌊ B ⌋ᵀ} ⌊ t ⌋ᵗ (same-types e)
  syn-inl = refl
  inl[]ᵛ : {A B C : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ A} {e : C ≡ω Sumᵛ A B} {σ : Subᵛ Δᵛ Γᵛ} {X : Tyᵛ Δᵛ i} {e' : X ≡ω C [ σ ]ᵛᵀ} →
    inlᵛ {A = A} {B} t e [ σ ]ᵛ e' ≡ω inlᵛ {A = A [ σ ]ᵛᵀ} {B [ σ ]ᵛᵀ} (t [ σ ]ᵛ refl) (type-at σ e' e)
  inl[]ᵛ {e = refl} {e' = refl} = refl
{-# REWRITE syn-inl inl[]ᵛ #-}

opaque
  unfolding Sumᵛ

  inrᵛ : {A B C : Tyᵛ Γᵛ i} → Tmᵛ Γᵛ B → C ≡ω Sumᵛ A B → Tmᵛ Γᵛ C
  inrᵛ {A = A} {B} {C} t e = both (inr {A = Whole-ty.syn A} {Whole-ty.syn B} (Whole-tm.syn t) (same-types e))
    (retype {Aᴹ = Sumᶜ (Whole-ty.val A) (Whole-ty.val B)} {Whole-ty.val C} (is-type e) (inrᶜ {Aᴹ = Whole-ty.val A} {Whole-ty.val B} (Whole-tm.val t)))

  syn-inr : {A B C : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ B} {e : C ≡ω Sumᵛ A B} → ⌊ inrᵛ {A = A} {B} t e ⌋ᵗ ≡ inr {A = ⌊ A ⌋ᵀ} {⌊ B ⌋ᵀ} ⌊ t ⌋ᵗ (same-types e)
  syn-inr = refl
  inr[]ᵛ : {A B C : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ B} {e : C ≡ω Sumᵛ A B} {σ : Subᵛ Δᵛ Γᵛ} {X : Tyᵛ Δᵛ i} {e' : X ≡ω C [ σ ]ᵛᵀ} →
    inrᵛ {A = A} {B} t e [ σ ]ᵛ e' ≡ω inrᵛ {A = A [ σ ]ᵛᵀ} {B [ σ ]ᵛᵀ} (t [ σ ]ᵛ refl) (type-at σ e' e)
  inr[]ᵛ {e = refl} {e' = refl} = refl
{-# REWRITE syn-inr inr[]ᵛ #-}
