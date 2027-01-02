module Terms.JoinedPairs where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Pairs
open import Syntax.Kan
open import Terms.Along
open import Terms.Fill

-- The parts of sides and of a base that are pairs
module Pair-sides {Γ : Con} {i : Nat} (F : Family Γ i) {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Γ ▷I ▷F s) (Σ (dom F) (cod F) [ pI ∘ pF ]T)) (a : Tm Γ (Σ (dom F) (cod F)))
    (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl) where
  A = dom F
  B = cod F

  front : ∀ {Δ} (σ : Sub Δ Γ) → Tm Δ (Σ A B [ σ ]T) → Tm Δ (A [ σ ]T)
  front σ t = part₁ {A = A [ σ ]T} {B [ σ ↑ ]T} t refl refl

  fronts : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)
  fronts = front (pI ∘ pF) u

  fronts-meet : front id a [ pF {r = r} ] refl ≡ fronts [ sides-start c ] refl
  fronts-meet = cong (front pF) b

  -- The second parts are composed along the way of the first parts.
  module Following (w : Tm (Γ ▷I) (A [ pI ]T)) (on : w [ pF {r = s} ] refl ≡ fronts) (begins : w [ ⟨ start ⟩I ] refl ≡ front id a) where
    line : Sub (Γ ▷I) (Γ ▷ A)
    line = _,_[_] {A = A} pI w refl

    backs : Tm (Γ ▷I ▷F s) (B [ line ∘ pF ]T)
    backs = part₂ {A = A [ pI ∘ pF ]T} {B [ (pI ∘ pF) ↑ ]T} u refl (cong (λ v → B [ _,_[_] {A = A} (pI ∘ pF) v refl ]T) on)

    back : Tm Γ (B [ line ∘ ⟨ start ⟩I ]T)
    back = part₂ {A = A} {B} a refl (cong (λ v → B [ _,_[_] {A = A} id v refl ]T) begins)

    backs-meet : back [ pF {r = r} ] refl ≡ backs [ sides-start c ] refl
    backs-meet = same-back b _ _
      where
      same-back : {v v' : Tm (Γ ▷F r) (Σ A B [ pF ]T)} → v ≡ v' → {X : Ty (Γ ▷F r) i} (e : X ≡ B [ _,_[_] {A = A} pF (front pF v) refl ]T) (e' : X ≡ B [ _,_[_] {A = A} pF (front pF v') refl ]T) →
        part₂ {A = A [ pF ]T} {B [ pF ↑ ]T} v refl e ≡ part₂ {A = A [ pF ]T} {B [ pF ↑ ]T} v' refl e'
      same-back refl e e' = refl

    joined : Tm Γ (Σ A B)
    joined = pair {A = A} {B} (w [ ⟨ finish ⟩I ] refl) (Along.composed (B [ line ]T) {r} {s} c backs back backs-meet) refl

  open Fill A {r} {s} c fronts (front id a) fronts-meet using (fill; fill-on; fill-start) public

  fill-sides : fill [ pF {r = s} ] refl ≡ fronts
  fill-sides = fill-on pF (trans (sym (cong (_[ pF ]I) c)) on-face)

  joined-pairs : Tm Γ (Σ A B)
  joined-pairs = Following.joined fill fill-sides fill-start
