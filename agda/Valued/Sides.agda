module Valued.Sides (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Model.Sorts using (Σω; _,_; fst; snd; fstω)
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Cubes.Faces Variables
open import Cubes.Kan Variables hiding (sides)
open import Cubes.KanReached Variables
open import Cubes.KanArrows Variables using (yo; yo-self)
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Regions Variables
open import Cubes.Regions Variables using (Region; covers; leaveᶜ; is-inside)
open import Valued.Moves Variables using (whole-tm)
open import Valued.Joins Variables using (sides-startᵛ; sides-finishᵛ)
open import Valued.Cubes Variables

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

-- A term that is known in a region of a cube
opaque
  unfolding saysᵛ inside? regionᵛ pRᵛ

  partᵛ : (A : Tyᵛ (yoᵛ Ψ) i) (t : Tm (cube Ψ) ⌊ A ⌋ᵀ) (P : Part (saysᵛ A) t) → {X : Tyᵛ (yoᵛ Ψ ▷Rᵛ regionᵛ (known-on P)) i} → X ≡ω A [ pRᵛ {K = regionᵛ (known-on P)} ]ᵛᵀ → Tmᵛ (yoᵛ Ψ ▷Rᵛ regionᵛ (known-on P)) X
  partᵛ A t P {X} e = both (t [ id ] same-types e) (retype {t = t} {Aᴹ = Whole-ty.val A [ leaveᶜ {K = regionᵛ (known-on P)} ]ᶜ} {Whole-ty.val X} (is-type e) (tm (λ Φ γ x → known P Φ γ (is-inside (at x Φ id))) (λ Φ γ x Φ' ρ → known-shift P Φ γ (is-inside (at x Φ id)) Φ' ρ)))

  syn-part : {A : Tyᵛ (yoᵛ Ψ) i} {t : Tm (cube Ψ) ⌊ A ⌋ᵀ} {P : Part (saysᵛ A) t} {X : Tyᵛ (yoᵛ Ψ ▷Rᵛ regionᵛ (known-on P)) i} {e : X ≡ω A [ pRᵛ {K = regionᵛ (known-on P)} ]ᵛᵀ} → ⌊ partᵛ A t P e ⌋ᵗ ≡ t [ id ] same-types e
  syn-part = refl
{-# REWRITE syn-part #-}

opaque
  unfolding partᵛ sidesᵛ

  part-atᵛ : {A : Tyᵛ (yoᵛ Ψ) i} {t : Tm (cube Ψ) ⌊ A ⌋ᵀ} {P : Part (saysᵛ A) t} (δ : Φ ⇒ Ψ) → partᵛ A t P refl [ _↑Rᵛ {K = regionᵛ (known-on P)} (onᵛ δ) ]ᵛ refl ≡ω partᵛ (A [ onᵛ δ ]ᵛᵀ) (t [ δ ] refl) (P ∣ᵖ δ) refl
  part-atᵛ δ = refl

  part-there : {A : Tyᵛ (yoᵛ Ψ) i} {t : Tm (cube Ψ) ⌊ A ⌋ᵀ} (P : Part (saysᵛ A) t) (f : covers (known-on P) Ψ id ≡ true) →
    atᵛ A (partᵛ A t P refl [ _,Rᵛ_ {K = regionᵛ (known-on P)} idᵛ (everywhere {K = regionᵛ (known-on P)} f) ]ᵛ refl) ≡ known P Ψ id f
  part-there P f = refl
