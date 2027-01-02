import Cubes.Decisions

module Valued.JoinedPairs (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Pairs
open import Syntax.Kan
import Terms.JoinedPairs
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Pairs Variables
open import Valued.Moves Variables
open import Valued.Joins Variables
open import Valued.Families Variables
open import Valued.Along Variables decisions
open import Valued.Fill Variables decisions

same-secondᵛ : {A : Tyᵛ Γᵛ i} {B : Tyᵛ (Γᵛ ▷ᵛ A) i} {v v' : Tmᵛ Γᵛ (Σᵛ A B)} → v ≡ω v' → {X : Tyᵛ Γᵛ i} (e : X ≡ω B [ ⟨ part₁ᵛ {A = A} {B} v refl refl ⟩ᵛ ]ᵛᵀ) (e' : X ≡ω B [ ⟨ part₁ᵛ {A = A} {B} v' refl refl ⟩ᵛ ]ᵛᵀ) →
  part₂ᵛ {A = A} {B} v refl e ≡ω part₂ᵛ {A = A} {B} v' refl e'
same-secondᵛ refl e e' = refl

-- The parts of sides and of a base that are pairs, together with their values
module Pair-sidesᵛ {Γ : Conᵛ} {i : Nat} (F : Familyᵛ Γ i) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I)
    (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (Σᵛ (type-of (domᵛ F)) (type-of (codᵛ F)) [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (Σᵛ (type-of (domᵛ F)) (type-of (codᵛ F))))
    (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) where
  A : Tyᵛ Γ i
  A = type-of (domᵛ F)
  B : Tyᵛ (Γ ▷ᵛ A) i
  B = type-of (codᵛ F)

  front : ∀ {Δ} (σ : Subᵛ Δ Γ) → Tmᵛ Δ (Σᵛ A B [ σ ]ᵛᵀ) → Tmᵛ Δ (A [ σ ]ᵛᵀ)
  front σ t = part₁ᵛ {A = A [ σ ]ᵛᵀ} {B [ σ ↑ᵛ ]ᵛᵀ} t refl refl

  fronts : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)
  fronts = front (pIᵛ ∘ᵛ pFᵛ {r = s}) u

  fronts-meet : front idᵛ a [ pFᵛ {r = r} ]ᵛ refl ≡ω fronts [ sides-startᵛ {r = r} {s} c ]ᵛ refl
  fronts-meet = congω (front (pFᵛ {r = r})) b

  -- The second parts are composed along the way of the first parts.
  module Following (w : Tmᵛ (Γ ▷Iᵛ) (A [ pIᵛ ]ᵛᵀ)) (on : w [ pFᵛ {r = s} ]ᵛ refl ≡ω fronts) (begins : w [ ⟨ start ⟩Iᵛ ]ᵛ refl ≡ω front idᵛ a) where
    line : Subᵛ (Γ ▷Iᵛ) (Γ ▷ᵛ A)
    line = _,_[_]ᵛ {A = A} pIᵛ w refl

    backs : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (B [ line ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)
    backs = part₂ᵛ {A = A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ} {B [ (pIᵛ ∘ᵛ pFᵛ {r = s}) ↑ᵛ ]ᵛᵀ} u refl (congω (λ v → B [ _,_[_]ᵛ {A = A} (pIᵛ ∘ᵛ pFᵛ {r = s}) v refl ]ᵛᵀ) on)

    back : Tmᵛ Γ (B [ line ∘ᵛ ⟨ start ⟩Iᵛ ]ᵛᵀ)
    back = part₂ᵛ {A = A} {B} a refl (congω (λ v → B [ _,_[_]ᵛ {A = A} idᵛ v refl ]ᵛᵀ) begins)

    backs-meet : back [ pFᵛ {r = r} ]ᵛ refl ≡ω backs [ sides-startᵛ {r = r} {s} c ]ᵛ refl
    backs-meet = same-secondᵛ {A = A [ pFᵛ {r = r} ]ᵛᵀ} {B [ pFᵛ {r = r} ↑ᵛ ]ᵛᵀ} b _ _

    joined : Tmᵛ Γ (Σᵛ A B)
    joined = pairᵛ {A = A} {B} (w [ ⟨ finish ⟩Iᵛ ]ᵛ refl) (Alongᵛ.composed (codᵛ F [ line ]ᴷᵛ) {r} {s} c backs back backs-meet) refl

  open Fillᵛ (domᵛ F) {r} {s} c fronts (front idᵛ a) fronts-meet using (fill; fill-on; fill-start)

  fill-sides : fill [ pFᵛ {r = s} ]ᵛ refl ≡ω fronts
  fill-sides = transω (fill-on (pFᵛ {r = s}) (trans (sym (cong (_[ pF ]I) c)) on-face)) (in-place {s = s} fronts _ refl refl)

  joined-pairs : Tmᵛ Γ (Σᵛ A B)
  joined-pairs = Following.joined fill fill-sides fill-start
