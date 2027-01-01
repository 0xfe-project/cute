module Terms.PathMoves where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Terms.EndFaces
open import Syntax.Paths
open import Syntax.Kan
open import Terms.Along
open import Terms.CarriedPaths
open import Terms.PathSides

-- Carrying a path along a line of ends that stays the same where r is reached
module Carry-path {Γ : Con} {i : Nat} (P : Ends (Γ ▷I) i) (r : Int Γ) (c : Unchangingₑ P r) (t : Tm Γ (Paths-in P [ ⟨ start ⟩I ]T)) where
  staying : Tm (Γ ▷I ▷F r [ pI ]I) (Paths-in P [ pF ]T)
  staying = t [ pI ∘ pF ] cong (λ (Q : Ends (Γ ▷F r ▷I) i) → Paths-in Q [ to-line ]T) c
    where
    to-line : Sub (Γ ▷I ▷F r [ pI ]I) (Γ ▷F r ▷I)
    to-line = _,F_ {r = r} (pI ∘ pF) on-face ,I (qI [ pF ]I)

  open Path-sides P {r} {r [ pI ]I} refl staying t refl public

  carried-points : Tm (Γ ▷I) (line [ ⟨ finish ⟩I ]T)
  carried-points = Along.composed line {face} {faces} on-line sides base meet

  opaque
    carried-line : Tm (Γ ▷I) (line [ ⟨ finish ⟩I ]T)
    carried-line = carried-points

    carried-line-is : carried-line ≡ carried-points
    carried-line-is = refl

    line-reached : ∀ {Δ} (τ : Sub Δ (Γ ▷I)) (f : face [ τ ]I ≡ finish) (g : faces [ τ ,I finish ]I ≡ finish) → carried-line [ τ ] refl ≡ sides [ (τ ,I finish) ,F g ] refl
    line-reached τ f g = along-on line {face} {faces} on-line sides base meet τ f g

  carried : Tm Γ (Paths-in P [ ⟨ finish ⟩I ]T)
  carried = Result.path carried-line line-reached

-- Composing paths between the same ends
module Join-path {Γ : Con} {i : Nat} (Q : Ends Γ i) {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Γ ▷I ▷F s) (Paths-in Q [ pI ∘ pF ]T)) (a : Tm Γ (Paths-in Q))
    (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl) where
  open Path-sides (Q [ pI ]ₑ) {r} {s} c u a b public

  same-line : line ≡ over Q [ pI ]T
  same-line = refl

  joined-points : Tm (Γ ▷I) (over Q)
  joined-points = comp-in (over Q) {line} same-line {face} {faces} on-line sides base meet

  opaque
    joined-line : Tm (Γ ▷I) (over Q)
    joined-line = joined-points

    joined-line-is : joined-line ≡ joined-points
    joined-line-is = refl

    line-reached : ∀ {Δ} (τ : Sub Δ (Γ ▷I)) (f : face [ τ ]I ≡ finish) (g : faces [ τ ,I finish ]I ≡ finish) → joined-line [ τ ] refl ≡ sides [ (τ ,I finish) ,F g ] refl
    line-reached τ f g = comp-in-on (over Q) {line} same-line {face} {faces} on-line sides base meet τ f g refl

  joined : Tm Γ (Paths-in Q)
  joined = Result.path joined-line line-reached
