open import Cubes.Decisions

module Valued.SumSides (decisions : Decisions) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Cubes.Base
open import Valued.Contexts
open import Valued.Faces
open import Valued.Joins using (sides-startᵛ; same-terms)
open import Valued.Cubes
open import Valued.Points decisions
open import Valued.Sums
open import Valued.SumViews
open Decisions decisions using (same-on-face)

-- Substituting equal substitutions gives equal terms.
same-places : {A : Tyᵛ Γᵛ i} (t : Tmᵛ Γᵛ A) {σ σ' : Subᵛ Δᵛ Γᵛ} → σ ≡ω σ' → ∀ {X} {e : X ≡ω A [ σ ]ᵛᵀ} {e' : X ≡ω A [ σ' ]ᵛᵀ} → t [ σ ]ᵛ e ≡ω t [ σ' ]ᵛ e'
same-places t refl = refl

-- Sides in a sum over a cube come from the type that their start comes from.
module _ {Φ : Cube} (A B : Tyᵛ (yoᵛ Φ) i) {r : Int (cube Φ)} {s : Int (cube Φ ▷I)} (c : s ≡ r [ pI ]I) where
  private
    sides : Subᵛ (yoᵛ Φ ▷Iᵛ ▷Fᵛ s) (yoᵛ Φ)
    sides = pIᵛ ∘ᵛ pFᵛ {r = s}

  module _ {Φ' : Cube} (σ : Subᵛ (yoᵛ Φ') (yoᵛ Φ ▷Iᵛ ▷Fᵛ s)) where
    under : r [ pI ∘ pF ∘ ⌊ σ ⌋ˢ ]I ≡ finish
    under = trans (sym (cong (_[ pF ∘ ⌊ σ ⌋ˢ ]I) c)) (cong (_[ ⌊ σ ⌋ˢ ]I) on-face)

    -- The whole line that a place on the sides is on
    line : Subᵛ (yoᵛ (Φ' +)) (yoᵛ Φ ▷Iᵛ ▷Fᵛ s)
    line = _,Fᵛ_ {r = s} ((sides ∘ᵛ σ ∘ᵛ onᵛ {yoᵛ (Φ' +)} pI) ,Iᵛ qI) (trans (cong (_[ (pI ∘ pF ∘ ⌊ σ ⌋ˢ ∘ pI) ,I qI ]I) c) (cong (_[ pI ]I) under))

    place : Subᵛ (yoᵛ Φ') (yoᵛ (Φ' +))
    place = onᵛ {yoᵛ Φ'} {Φ' +} ⟨ qI [ pF ∘ ⌊ σ ⌋ˢ ]I ⟩I

    on-line : line ∘ᵛ place ≡ω σ
    on-line = into-face {r = s} (from-partsᵛ (pFᵛ {r = s} ∘ᵛ σ)) (cong (_[ ⌊ place ⌋ˢ ]I) (trans (cong (_[ (pI ∘ pF ∘ ⌊ σ ⌋ˢ ∘ pI) ,I qI ]I) c) (cong (_[ pI ]I) under))) (cong (_[ ⌊ σ ⌋ˢ ]I) on-face)

  left-again : ∀ {Φ'} {A B : Tyᵛ (yoᵛ Φ') i} {t : Tmᵛ (yoᵛ Φ') (Sumᵛ A B)} (d a : Tmᵛ (yoᵛ Φ') A) → inlᵛ {A = A} {B} a refl ≡ω t → inlᵛ {A = A} {B} (leftᵛ A B d t refl) refl ≡ω t
  left-again d a refl = refl

  module _ (u : Tmᵛ (yoᵛ Φ ▷Iᵛ ▷Fᵛ s) (Sumᵛ A B [ sides ]ᵛᵀ)) (a : Tmᵛ (yoᵛ Φ) A) (b : inlᵛ {A = A} {B} a refl [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) where
    left-sides : Tmᵛ (yoᵛ Φ ▷Iᵛ ▷Fᵛ s) (A [ sides ]ᵛᵀ)
    left-sides = leftᵛ (A [ sides ]ᵛᵀ) (B [ sides ]ᵛᵀ) (a [ sides ]ᵛ refl) u refl

    sides-left-at : ∀ {Φ'} (σ : Subᵛ (yoᵛ Φ') (yoᵛ Φ ▷Iᵛ ▷Fᵛ s)) → inlᵛ {A = A [ sides ]ᵛᵀ} {B [ sides ]ᵛᵀ} left-sides refl [ σ ]ᵛ refl ≡ω u [ σ ]ᵛ refl
    sides-left-at {Φ'} σ = by (viewᵛ (u [ line σ ]ᵛ refl))
      where
      by : View (A [ sides ∘ᵛ σ ∘ᵛ onᵛ pI ]ᵛᵀ) (B [ sides ∘ᵛ σ ∘ᵛ onᵛ pI ]ᵛᵀ) (u [ line σ ]ᵛ refl) → inlᵛ {A = A [ sides ]ᵛᵀ} {B [ sides ]ᵛᵀ} left-sides refl [ σ ]ᵛ refl ≡ω u [ σ ]ᵛ refl
      by (from-left a' e) = left-again (a [ sides ∘ᵛ σ ]ᵛ refl) (a' [ place σ ]ᵛ refl) (transω (congω (_[ place σ ]ᵛ refl) e) (same-places u (on-line σ)))
      by (from-right a' e) = nothingω (apart (transω (congω (_[ _,Fᵛ_ {r = r} (sides ∘ᵛ σ) (under σ) ]ᵛ refl) b) (symω (congω (_[ onᵛ {yoᵛ Φ'} {Φ' +} ⟨ start ⟩I ]ᵛ refl) e))))

    sides-left : inlᵛ {A = A [ sides ]ᵛᵀ} {B [ sides ]ᵛᵀ} left-sides refl ≡ω u
    sides-left = terms-equal
      (same-on-face (Φ +) s _ _ λ Φ' γ f → same-terms (sides-left-at (_,Fᵛ_ {r = s} (onᵛ {yoᵛ Φ'} (pI ∘ γ) ,Iᵛ (qI [ γ ]I)) f)))
      λ Φ' γ x → sides-left-at (fromᵛ x)

    left-start : a [ pFᵛ {r = r} ]ᵛ refl ≡ω left-sides [ sides-startᵛ {r = r} {s} c ]ᵛ refl
    left-start = congω (λ v → leftᵛ (A [ pFᵛ ]ᵛᵀ) (B [ pFᵛ ]ᵛᵀ) (a [ pFᵛ {r = r} ]ᵛ refl) v refl) b

  right-again : ∀ {Φ'} {A B : Tyᵛ (yoᵛ Φ') i} {t : Tmᵛ (yoᵛ Φ') (Sumᵛ A B)} (d a : Tmᵛ (yoᵛ Φ') B) → inrᵛ {A = A} {B} a refl ≡ω t → inrᵛ {A = A} {B} (rightᵛ A B d t refl) refl ≡ω t
  right-again d a refl = refl

  module _ (u : Tmᵛ (yoᵛ Φ ▷Iᵛ ▷Fᵛ s) (Sumᵛ A B [ sides ]ᵛᵀ)) (a : Tmᵛ (yoᵛ Φ) B) (b : inrᵛ {A = A} {B} a refl [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) where
    right-sides : Tmᵛ (yoᵛ Φ ▷Iᵛ ▷Fᵛ s) (B [ sides ]ᵛᵀ)
    right-sides = rightᵛ (A [ sides ]ᵛᵀ) (B [ sides ]ᵛᵀ) (a [ sides ]ᵛ refl) u refl

    sides-right-at : ∀ {Φ'} (σ : Subᵛ (yoᵛ Φ') (yoᵛ Φ ▷Iᵛ ▷Fᵛ s)) → inrᵛ {A = A [ sides ]ᵛᵀ} {B [ sides ]ᵛᵀ} right-sides refl [ σ ]ᵛ refl ≡ω u [ σ ]ᵛ refl
    sides-right-at {Φ'} σ = by (viewᵛ (u [ line σ ]ᵛ refl))
      where
      by : View (A [ sides ∘ᵛ σ ∘ᵛ onᵛ pI ]ᵛᵀ) (B [ sides ∘ᵛ σ ∘ᵛ onᵛ pI ]ᵛᵀ) (u [ line σ ]ᵛ refl) → inrᵛ {A = A [ sides ]ᵛᵀ} {B [ sides ]ᵛᵀ} right-sides refl [ σ ]ᵛ refl ≡ω u [ σ ]ᵛ refl
      by (from-right a' e) = right-again (a [ sides ∘ᵛ σ ]ᵛ refl) (a' [ place σ ]ᵛ refl) (transω (congω (_[ place σ ]ᵛ refl) e) (same-places u (on-line σ)))
      by (from-left a' e) = nothingω (apart (transω (congω (_[ onᵛ {yoᵛ Φ'} {Φ' +} ⟨ start ⟩I ]ᵛ refl) e) (symω (congω (_[ _,Fᵛ_ {r = r} (sides ∘ᵛ σ) (under σ) ]ᵛ refl) b))))

    sides-right : inrᵛ {A = A [ sides ]ᵛᵀ} {B [ sides ]ᵛᵀ} right-sides refl ≡ω u
    sides-right = terms-equal
      (same-on-face (Φ +) s _ _ λ Φ' γ f → same-terms (sides-right-at (_,Fᵛ_ {r = s} (onᵛ {yoᵛ Φ'} (pI ∘ γ) ,Iᵛ (qI [ γ ]I)) f)))
      λ Φ' γ x → sides-right-at (fromᵛ x)

    right-start : a [ pFᵛ {r = r} ]ᵛ refl ≡ω right-sides [ sides-startᵛ {r = r} {s} c ]ᵛ refl
    right-start = congω (λ v → rightᵛ (A [ pFᵛ ]ᵛᵀ) (B [ pFᵛ ]ᵛᵀ) (a [ pFᵛ {r = r} ]ᵛ refl) v refl) b
