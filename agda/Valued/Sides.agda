module Valued.Sides where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Model.Sorts using (Σω; _,_; fst; snd; fstω)
open import Cubes.Base
open import Cubes.Contexts
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Cubes.Faces
open import Cubes.Kan hiding (sides)
open import Cubes.KanReached
open import Cubes.KanArrows using (yo; yo-self)
open import Valued.Contexts
open import Valued.Faces
open import Valued.Moves using (whole-tm)
open import Valued.Joins using (sides-startᵛ; sides-finishᵛ)
open import Valued.Cubes

-- Sides and a base over a cube, as terms with their values
opaque
  unfolding saysᵛ pFᵛ

  sidesᵛ : (A : Tyᵛ (yoᵛ Ψ) i) (s : Int (cube Ψ ▷I)) (u : Tm (cube Ψ ▷I ▷F s) (⌊ A ⌋ᵀ [ pI ∘ pF ]T)) → Sides (saysᵛ A) s u →
    {X : Tyᵛ (yoᵛ Ψ ▷Iᵛ ▷Fᵛ s) i} → X ≡ω A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ → Tmᵛ (yoᵛ Ψ ▷Iᵛ ▷Fᵛ s) X
  sidesᵛ A s u U {X} e = both (u [ id ] same-types e) (retype {t = u} {Aᴹ = Whole-ty.val A [ pIᴹ ∘ᴹ outᶜ {r = s} ]ᶜ} {Whole-ty.val X} (is-type e) (tm (λ Φ γ x → side U Φ (pF ∘ γ) (cong (_[ γ ]I) on-face)) (λ Φ γ x Φ' ρ → side-shift U Φ (pF ∘ γ) (cong (_[ γ ]I) on-face) Φ' ρ)))

  baseᵛ : (A : Tyᵛ (yoᵛ Ψ) i) (a : Tm (cube Ψ) ⌊ A ⌋ᵀ) → Good (saysᵛ A) a → Tmᵛ (yoᵛ Ψ) A
  baseᵛ A a g = both a (tm (λ Φ ρ x → val g Φ ρ) (λ Φ ρ x Φ' ρ' → val-shift g Φ ρ Φ' ρ'))

  syn-sides : {A : Tyᵛ (yoᵛ Ψ) i} {s : Int (cube Ψ ▷I)} {u : Tm (cube Ψ ▷I ▷F s) (⌊ A ⌋ᵀ [ pI ∘ pF ]T)} {U : Sides (saysᵛ A) s u} {X : Tyᵛ (yoᵛ Ψ ▷Iᵛ ▷Fᵛ s) i} {e : X ≡ω A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ} → ⌊ sidesᵛ A s u U e ⌋ᵗ ≡ u [ id ] same-types e
  syn-sides = refl
  syn-base : {A : Tyᵛ (yoᵛ Ψ) i} {a : Tm (cube Ψ) ⌊ A ⌋ᵀ} {g : Good (saysᵛ A) a} → ⌊ baseᵛ A a g ⌋ᵗ ≡ a
  syn-base = refl
{-# REWRITE syn-sides syn-base #-}

opaque
  unfolding sidesᵛ

  meetsᵛ : (A : Tyᵛ (yoᵛ Ψ) i) {r : Int (cube Ψ)} {s : Int (cube Ψ ▷I)} (c : s ≡ r [ pI ]I) {u : Tm (cube Ψ ▷I ▷F s) (⌊ A ⌋ᵀ [ pI ∘ pF ]T)} {a : Tm (cube Ψ) ⌊ A ⌋ᵀ}
    (U : Sides (saysᵛ A) s u) (g : Good (saysᵛ A) a) (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl) → Meets (saysᵛ A) {r} c U g b →
    baseᵛ A a g [ pFᵛ {r = r} ]ᵛ refl ≡ω sidesᵛ A s u U refl [ sides-startᵛ {r = r} {s} c ]ᵛ refl
  meetsᵛ A {r} c U g b m = whole-tm (tm-same {Aᴹ = Whole-ty.val A [ outᶜ {r = r} ]ᶜ} _ _ b λ Φ γ x →
    valued-same (cong (_[ γ ] refl) b) (m Φ (pF ∘ γ) (cong (_[ γ ]I) on-face)))

  sides-atᵛ : {A : Tyᵛ (yoᵛ Ψ) i} {s : Int (cube Ψ ▷I)} {u : Tm (cube Ψ ▷I ▷F s) (⌊ A ⌋ᵀ [ pI ∘ pF ]T)} {U : Sides (saysᵛ A) s u} (δ : Φ ⇒ Ψ) →
    sidesᵛ A s u U refl [ _↑Fᵛ {r = s} (onᵛ δ ↑Iᵛ) ]ᵛ refl ≡ω sidesᵛ (A [ onᵛ δ ]ᵛᵀ) (s [ δ ↑I ]I) (u [ δ ↑I ↑F ] refl) (sides-at U _ δ) refl
  sides-atᵛ δ = refl

  base-atᵛ : {A : Tyᵛ (yoᵛ Ψ) i} {a : Tm (cube Ψ) ⌊ A ⌋ᵀ} {g : Good (saysᵛ A) a} (δ : Φ ⇒ Ψ) → baseᵛ A a g [ onᵛ δ ]ᵛ refl ≡ω baseᵛ (A [ onᵛ δ ]ᵛᵀ) (a [ δ ] refl) (g ∣ᵍ δ)
  base-atᵛ δ = refl

  finish-at : {A : Tyᵛ (yoᵛ Ψ) i} {r : Int (cube Ψ)} {s : Int (cube Ψ ▷I)} (c : s ≡ r [ pI ]I) {u : Tm (cube Ψ ▷I ▷F s) (⌊ A ⌋ᵀ [ pI ∘ pF ]T)} (U : Sides (saysᵛ A) s u) (f : r ≡ finish) →
    atᵛ A (sidesᵛ A s u U refl [ sides-finishᵛ {r = r} {s} c f ]ᵛ refl) ≡ side U Ψ (id ,I finish) (trans (cong (_[ id ,I finish ]I) c) f)
  finish-at c U f = refl
