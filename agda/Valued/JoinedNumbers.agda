open import Cubes.Decisions

module Valued.JoinedNumbers (decisions : Decisions) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Numbers
open import Syntax.Kan
open import Syntax.NumberOperations
open import Model.Sorts using (Σω; _,_)
open import Cubes.Base
open import Cubes.Contexts
open Contexts contexts
open import Cubes.Recursion using (Number)
open import Cubes.Faces
open import Cubes.KanReached using (tm-same; valued-same; kind-at)
open import Cubes.Numbers using (ℕᶜ)
open import Cubes.KanNumbers decisions
open import Valued.Contexts
open import Valued.Faces
open import Valued.Moves using (whole-tm)
open import Valued.Joins using (sides-startᵛ; sides-finishᵛ; same-terms; tm-parts; moved-terms)
open import Valued.Numbers

opaque
  unfolding ℕᵛ pFᵛ

  joinᴺ : {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) ℕᵛ) (a : Tmᵛ Γᵛ ℕᵛ) → a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl → Tmᵛ Γᵛ ℕᵛ
  joinᴺ {r = r} {s} c u a b = both (comp {A = ℕ} {r} {s} c (Whole-tm.syn u) (Whole-tm.syn a) (same-terms b) refl) (Sides.composedᶜ {r = r} {s} c (same-terms b) (Whole-tm.val u) (Whole-tm.val a))

  joinᴺ-syn : {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) ℕᵛ) (a : Tmᵛ Γᵛ ℕᵛ) (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl)
    (b' : ⌊ a ⌋ᵗ [ pF {r = r} ] refl ≡ ⌊ u ⌋ᵗ [ sides-start c ] refl) → ⌊ joinᴺ {r = r} {s} c u a b ⌋ᵗ ≡ comp {A = ℕ} {r} {s} c ⌊ u ⌋ᵗ ⌊ a ⌋ᵗ b' refl
  joinᴺ-syn c u a b b' = refl

  joinᴺ-moved : {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) ℕᵛ) (a : Tmᵛ Γᵛ ℕᵛ) (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) (σ : Subᵛ Δᵛ Γᵛ) →
    joinᴺ {r = r} {s} c u a b [ σ ]ᵛ refl ≡ω joinᴺ {r = r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (a [ σ ]ᵛ refl) (moved-terms (_↑Fᵛ {r = r} σ) b)
  joinᴺ-moved c u a b σ = refl

  joinᴺ-reached : {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) ℕᵛ) (a : Tmᵛ Γᵛ ℕᵛ) (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) (f : r ≡ finish) →
    joinᴺ {r = r} {s} c u a b ≡ω u [ sides-finishᵛ {r = r} {s} c f ]ᵛ refl
  joinᴺ-reached {Γᵛ} {r} {s} c u a b f = whole-tm (tm-same {Aᴹ = ℕᶜ} _ _ (comp-reached {A = ℕ} {r} {s} {c} {Whole-tm.syn u} {Whole-tm.syn a} {same-terms b} {e = refl} f) λ Ψ γ x →
    valued-same {X = kind-at (ℕᶜ {Γᴹ = Whole-con.val Γᵛ}) x} (cong (λ (v : Tm (Whole-con.syn Γᵛ) ℕ) → v [ γ ] refl) (comp-reached {A = ℕ} {r} {s} {c} {Whole-tm.syn u} {Whole-tm.syn a} {same-terms b} {e = refl} f))
      (Sides.composed-reached {r = r} {s} c (same-terms b) (Whole-tm.val u) (Whole-tm.val a) (λ Ψ γ x f → values-meet (tm-parts b) Ψ γ x f) Ψ γ x f))
    where
    values-meet : {t : Tm (Whole-con.syn Γᵛ ▷F r) ℕ} {tᴹ : Tmᴹ (faceᶜ (Whole-con.val Γᵛ) r) ℕᶜ t} {t' : Tm (Whole-con.syn Γᵛ ▷F r) ℕ} {tᴹ' : Tmᴹ (faceᶜ (Whole-con.val Γᵛ) r) ℕᶜ t'} →
      _≡ω_ {A = Σω (Tm (Whole-con.syn Γᵛ ▷F r) ℕ) (Tmᴹ (faceᶜ (Whole-con.val Γᵛ) r) ℕᶜ)} (t , tᴹ) (t' , tᴹ') → ∀ Ψ γ (x : Elem (Whole-con.val Γᵛ) Ψ γ) (f : r [ γ ]I ≡ finish) {e : t [ γ ,F f ] refl ≡ t' [ γ ,F f ] refl} →
      carry₀ (λ v _ → Number Ψ v) (value tᴹ Ψ (γ ,F f) (onto x f)) e ≡ value tᴹ' Ψ (γ ,F f) (onto x f)
    values-meet refl Ψ γ x f = refl
