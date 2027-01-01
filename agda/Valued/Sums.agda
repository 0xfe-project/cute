module Valued.Sums where

open import Equality
open import Syntax.Contexts
open import Syntax.Sums
open import Syntax.SumOperations using (left-or; right-or)
open import Model.Sorts using (Σω; _,_)
open import Cubes.Base
open import Cubes.Contexts
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Cubes.Sums using (Sumᶜ; inlᶜ; inrᶜ; casesᶜ; by-element-moved)
open import Valued.Contexts
open import Valued.Moves using (whole-tm)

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
  unfolding inlᵛ

  leftᵛ : (A B : Tyᵛ Γᵛ i) {D : Tyᵛ Γᵛ i} → Tmᵛ Γᵛ A → Tmᵛ Γᵛ (Sumᵛ A B) → D ≡ω A → Tmᵛ Γᵛ D
  leftᵛ A B {D} d t e = both (left-or {A = Whole-ty.syn A} {Whole-ty.syn B} (Whole-tm.syn d) (Whole-tm.syn t) [ id ] same-types e)
    (retype {Aᴹ = Whole-ty.val A} {Whole-ty.val D} (is-type e) (casesᶜ (Whole-ty.val A) (Whole-ty.val B) (Whole-ty.val A [ pᶜ {Aᴹ = Sumᶜ (Whole-ty.val A) (Whole-ty.val B)} ]ᶜ) (newestᶜ {Aᴹ = Whole-ty.val A}) (pulled {Aᴹ = Whole-ty.val A} (Whole-tm.val d) (pᶜ {Aᴹ = Whole-ty.val B})) (Whole-tm.val t)))

  syn-left : {A B D : Tyᵛ Γᵛ i} {d : Tmᵛ Γᵛ A} {t : Tmᵛ Γᵛ (Sumᵛ A B)} {e : D ≡ω A} → ⌊ leftᵛ A B d t e ⌋ᵗ ≡ left-or {A = ⌊ A ⌋ᵀ} {⌊ B ⌋ᵀ} ⌊ d ⌋ᵗ ⌊ t ⌋ᵗ [ id ] same-types e
  syn-left = refl
  left[]ᵛ : {A B D : Tyᵛ Γᵛ i} {d : Tmᵛ Γᵛ A} {t : Tmᵛ Γᵛ (Sumᵛ A B)} {e : D ≡ω A} {σ : Subᵛ Δᵛ Γᵛ} {X : Tyᵛ Δᵛ i} {e' : X ≡ω D [ σ ]ᵛᵀ} →
    leftᵛ A B d t e [ σ ]ᵛ e' ≡ω leftᵛ (A [ σ ]ᵛᵀ) (B [ σ ]ᵛᵀ) (d [ σ ]ᵛ refl) (t [ σ ]ᵛ refl) (type-at σ e' e)
  left[]ᵛ {A = A} {B} {d = d} {t} {refl} {σ} {e' = refl} = whole-tm (congω (_ ,_) (tm-equal _ _ λ Ψ γ x → by-element-moved (Whole-ty.val A) (Whole-ty.val B) (Whole-ty.val A [ pᶜ {Aᴹ = Sumᶜ (Whole-ty.val A) (Whole-ty.val B)} ]ᶜ) (newestᶜ {Aᴹ = Whole-ty.val A}) (pulled {Aᴹ = Whole-ty.val A} (Whole-tm.val d) (pᶜ {Aᴹ = Whole-ty.val B})) (Whole-sub.val σ) x (values (Whole-tm.val t) (go (Whole-sub.val σ) x))))
  left-inl : {A B D : Tyᵛ Γᵛ i} {d a : Tmᵛ Γᵛ A} {e : Sumᵛ A B ≡ω Sumᵛ A B} {e' : D ≡ω A} → leftᵛ A B d (inlᵛ {A = A} {B} a e) e' ≡ω a [ idᵛ ]ᵛ e'
  left-inl {e' = refl} = refl
{-# REWRITE syn-left left[]ᵛ left-inl #-}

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

opaque
  unfolding inrᵛ

  rightᵛ : (A B : Tyᵛ Γᵛ i) {D : Tyᵛ Γᵛ i} → Tmᵛ Γᵛ B → Tmᵛ Γᵛ (Sumᵛ A B) → D ≡ω B → Tmᵛ Γᵛ D
  rightᵛ A B {D} d t e = both (right-or {A = Whole-ty.syn A} {Whole-ty.syn B} (Whole-tm.syn d) (Whole-tm.syn t) [ id ] same-types e)
    (retype {Aᴹ = Whole-ty.val B} {Whole-ty.val D} (is-type e) (casesᶜ (Whole-ty.val A) (Whole-ty.val B) (Whole-ty.val B [ pᶜ {Aᴹ = Sumᶜ (Whole-ty.val A) (Whole-ty.val B)} ]ᶜ) (pulled {Aᴹ = Whole-ty.val B} (Whole-tm.val d) (pᶜ {Aᴹ = Whole-ty.val A})) (newestᶜ {Aᴹ = Whole-ty.val B}) (Whole-tm.val t)))

  syn-right : {A B D : Tyᵛ Γᵛ i} {d : Tmᵛ Γᵛ B} {t : Tmᵛ Γᵛ (Sumᵛ A B)} {e : D ≡ω B} → ⌊ rightᵛ A B d t e ⌋ᵗ ≡ right-or {A = ⌊ A ⌋ᵀ} {⌊ B ⌋ᵀ} ⌊ d ⌋ᵗ ⌊ t ⌋ᵗ [ id ] same-types e
  syn-right = refl
  right[]ᵛ : {A B D : Tyᵛ Γᵛ i} {d : Tmᵛ Γᵛ B} {t : Tmᵛ Γᵛ (Sumᵛ A B)} {e : D ≡ω B} {σ : Subᵛ Δᵛ Γᵛ} {X : Tyᵛ Δᵛ i} {e' : X ≡ω D [ σ ]ᵛᵀ} →
    rightᵛ A B d t e [ σ ]ᵛ e' ≡ω rightᵛ (A [ σ ]ᵛᵀ) (B [ σ ]ᵛᵀ) (d [ σ ]ᵛ refl) (t [ σ ]ᵛ refl) (type-at σ e' e)
  right[]ᵛ {A = A} {B} {d = d} {t} {refl} {σ} {e' = refl} = whole-tm (congω (_ ,_) (tm-equal _ _ λ Ψ γ x → by-element-moved (Whole-ty.val A) (Whole-ty.val B) (Whole-ty.val B [ pᶜ {Aᴹ = Sumᶜ (Whole-ty.val A) (Whole-ty.val B)} ]ᶜ) (pulled {Aᴹ = Whole-ty.val B} (Whole-tm.val d) (pᶜ {Aᴹ = Whole-ty.val A})) (newestᶜ {Aᴹ = Whole-ty.val B}) (Whole-sub.val σ) x (values (Whole-tm.val t) (go (Whole-sub.val σ) x))))
  right-inr : {A B D : Tyᵛ Γᵛ i} {d a : Tmᵛ Γᵛ B} {e : Sumᵛ A B ≡ω Sumᵛ A B} {e' : D ≡ω B} → rightᵛ A B d (inrᵛ {A = A} {B} a e) e' ≡ω a [ idᵛ ]ᵛ e'
  right-inr {e' = refl} = refl
{-# REWRITE syn-right right[]ᵛ right-inr #-}
