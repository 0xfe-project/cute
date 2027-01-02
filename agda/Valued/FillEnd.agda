import Cubes.Decisions

module Valued.FillEnd (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables
open import Valued.Fill Variables decisions

-- The way of a composition finishes at the composition.
module _ {Γ : Conᵛ} {i : Nat} (A : Kan Γ i) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (type-of A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (type-of A)) (b : Starts A {r} {s} c u a) where
  open Fillᵛ A {r} {s} c u a b

  on-first : r [ pI ∘ pF {r = s} ]I ≡ finish
  on-first = trans (cong (_[ pF ]I) (sym c)) on-face

  at-end : Subᵛ (Γ ▷Iᵛ ▷Fᵛ s) (Γ ▷Iᵛ ▷Iᵛ ▷Fᵛ face [ pI ]I)
  at-end = _,Fᵛ_ {r = face [ pI ]I} ((⟨ finish ⟩Iᵛ ↑Iᵛ) ∘ᵛ pFᵛ {r = s}) on-first

  sides-at-end : way-sides [ at-end ]ᵛ refl ≡ω u
  sides-at-end = transω (side[] (pIᵛ ∘ᵛ pIᵛ ∘ᵛ pFᵛ {r = face [ pI ]I}) (qI [ pI ∘ pF ]I) (qI [ pF ]I) on-face at-end)
    (transω (side-on (pIᵛ ∘ᵛ pFᵛ {r = s}) finish (qI [ pF ]I) on-first on-first) (in-place {s = s} u _ refl refl))

  fill-finish : fill [ ⟨ finish ⟩Iᵛ ]ᵛ refl ≡ω compᵛ A {r} {s} c u a b refl
  fill-finish = transω (moved-terms ⟨ finish ⟩Iᵛ fill-is) (with-sides c (moved-terms (_↑Fᵛ {r = face} ⟨ finish ⟩Iᵛ) meet) on-first sides-at-end)
    where
    with-sides : ∀ {s'} (c' : s ≡ s') {v : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s') (type-of A [ pIᵛ ∘ᵛ pFᵛ {r = s'} ]ᵛᵀ)} {c₂ : s' ≡ r [ pI ]I} (b' : Starts A {r} {s'} c₂ v a) (h : s' [ pF {r = s} ]I ≡ finish) → v [ _,Fᵛ_ {r = s'} (pFᵛ {r = s}) h ]ᵛ refl ≡ω u →
      compᵛ A {r} {s'} c₂ v a b' refl ≡ω compᵛ A {r} {s} c u a b refl
    with-sides refl b' h refl = refl
