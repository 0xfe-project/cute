module Syntax.FunctionCompositions where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Functions
open import Syntax.Kan
open import Terms.JoinedFunctions

-- Composing functions is composing their results at every argument.
postulate
  comp-Π : {Γ : Con} {i : Nat} (F : Family Γ i) {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Γ ▷I ▷F s) (Π (dom F) (cod F) [ pI ∘ pF ]T)) (a : Tm Γ (Π (dom F) (cod F)))
    (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl) → comp {Γ} {i} {Π (dom F) (cod F)} {A = Π (dom F) (cod F)} {r} {s} c u a b refl ≡ Compose-function.joined-functions {Γ} {i} F {r} {s} c u a b
