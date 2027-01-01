module Syntax.PairOperations where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Pairs
open import Syntax.Kan
open import Terms.CarriedPairs
open import Terms.JoinedPairs

-- Carrying a pair is carrying its first part, and then its second part along the way of the first one.
postulate
  transp-Σ : {Γ : Con} {i : Nat} (F : Family (Γ ▷I) i) (r : Int Γ) (c : Unchanging (Σ (dom F) (cod F)) r) (c₂ : Unchanging₂ F r) (t : Tm Γ (Σ (dom F) (cod F) [ ⟨ start ⟩I ]T)) →
    transp {Γ} {i} {Σ (dom F) (cod F) [ ⟨ finish ⟩I ]T} (Σ (dom F) (cod F)) r c t refl ≡ Carry-pair.carried {Γ} {i} F r c₂ t

-- Composing pairs is composing their first parts, and then their second parts along the way of the first ones.
postulate
  comp-Σ : {Γ : Con} {i : Nat} (F : Family Γ i) {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Γ ▷I ▷F s) (Σ (dom F) (cod F) [ pI ∘ pF ]T)) (a : Tm Γ (Σ (dom F) (cod F)))
    (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl) → comp {Γ} {i} {Σ (dom F) (cod F)} {A = Σ (dom F) (cod F)} {r} {s} c u a b refl ≡ Pair-sides.joined-pairs {Γ} {i} F {r} {s} c u a b
