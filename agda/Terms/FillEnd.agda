module Terms.FillEnd where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Terms.Fill

-- The way of a composition finishes at the composition.
module _ {Γ : Con} {i : Nat} (A : Ty Γ i) {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)) (a : Tm Γ A) (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl) where
  open Fill A {r} {s} c u a b

  on-first : r [ pI ∘ pF {r = s} ]I ≡ finish
  on-first = trans (cong (_[ pF ]I) (sym c)) on-face

  sides-at-end : way-sides [ _,F_ {r = face [ pI ]I} ((⟨ finish ⟩I ↑I) ∘ pF {r = s}) on-first ] refl ≡ u
  sides-at-end = trans (side[] (pI ∘ pI ∘ pF) (qI [ pI ∘ pF ]I) (qI [ pF ]I) on-face (_,F_ {r = face [ pI ]I} ((⟨ finish ⟩I ↑I) ∘ pF {r = s}) on-first)) (side-on (pI ∘ pF) finish (qI [ pF ]I) on-first on-first)

  fill-finish : fill [ ⟨ finish ⟩I ] refl ≡ comp {A = A} {r} {s} c u a b refl
  fill-finish = trans (cong (λ v → v [ ⟨ finish ⟩I ] refl) fill-is) (with-sides c (cong (λ v → v [ ⟨ finish ⟩I ↑F ] refl) meet) on-first sides-at-end)
    where
    with-sides : ∀ {s'} (c' : s ≡ s') {v : Tm (Γ ▷I ▷F s') (A [ pI ∘ pF ]T)} {c₂ : s' ≡ r [ pI ]I} (b' : a [ pF {r = r} ] refl ≡ v [ sides-start c₂ ] refl) (h : s' [ pF {r = s} ]I ≡ finish) → v [ _,F_ {r = s'} pF h ] refl ≡ u →
      comp {A = A} {r} {s'} c₂ v a b' refl ≡ comp {A = A} {r} {s} c u a b refl
    with-sides refl b' h refl = refl
