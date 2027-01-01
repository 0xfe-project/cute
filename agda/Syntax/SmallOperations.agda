module Syntax.SmallOperations where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Small
open import Syntax.Kan

-- These types do not depend on anything, so nothing happens along their lines.
-- A composition of the only element of the unit type is that element.
postulate
  transp-Unit : (r : Int Γ) (c : Unchanging {Γ} Unit r) (t : Tm Γ Unit) {D : Ty Γ zero} (d : D ≡ Unit) → transp {Γ} Unit r c t d ≡ t [ id ] d
  transp-Empty : (r : Int Γ) (c : Unchanging {Γ} Empty r) (t : Tm Γ Empty) {D : Ty Γ zero} (d : D ≡ Empty) → transp {Γ} Empty r c t d ≡ t [ id ] d
  comp-unit : {r : Int Γ} {s : Int (Γ ▷I)} {c : s ≡ r [ pI ]I} {x : Unit ≡ Unit} {y : Unit ≡ Unit} {b : unit {X = Unit {Γ ▷F r}} refl ≡ unit refl} {X : Ty Γ zero} {e : X ≡ Unit} →
    comp {A = Unit} {r} {s} c (unit x) (unit y) b e ≡ unit e
{-# REWRITE comp-unit #-}
