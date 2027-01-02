import Cubes.Decisions

module Valued.PathMoves (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Terms.EndFaces
open import Syntax.Kan
open import Terms.CarriedPaths using (Unchangingₑ)
import Terms.PathSides
import Terms.PathMoves
import Terms.Along
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Paths Variables
open import Valued.Moves Variables
open import Valued.Joins Variables
open import Valued.Along Variables decisions
open import Valued.Changed Variables decisions
open import Valued.Ends Variables decisions
open import Valued.PathSides Variables decisions
open import Valued.PathResults Variables decisions using (same-along; path-reached; syn-sides; at-moved; module After)

to-line : {r : Int ⌊ Γᵛ ⌋} → Subᵛ (Γᵛ ▷Iᵛ ▷Fᵛ r [ pI ]I) (Γᵛ ▷Fᵛ r ▷Iᵛ)
to-line {r = r} = _,Fᵛ_ {r = r} (pIᵛ ∘ᵛ pFᵛ {r = r [ pI ]I}) on-face ,Iᵛ (qI [ pF ]I)

staying-type : (P : Endsᵛ (Γᵛ ▷Iᵛ) i) (r : Int ⌊ Γᵛ ⌋) → Unchangingₑᵛ P r → Pathsᵛ P [ pFᵛ {r = r [ pI ]I} ]ᵛᵀ ≡ω Pathsᵛ P [ ⟨ start ⟩Iᵛ ]ᵛᵀ [ pIᵛ ∘ᵛ pFᵛ {r = r [ pI ]I} ]ᵛᵀ
staying-type {Γᵛ = Γ} {i} P r c = transω (congω (λ σ → Pathsᵛ P [ σ ]ᵛᵀ) (symω (from-partsᵛ (pFᵛ {r = r [ pI ]I})))) (congω (λ (Q : Endsᵛ (Γ ▷Fᵛ r ▷Iᵛ) i) → Pathsᵛ Q [ to-line {r = r} ]ᵛᵀ) c)

-- Carrying a path along a line of ends that stays the same where r is reached
module Carry-pathᵛ {Γ : Conᵛ} {i : Nat} (P : Endsᵛ (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) (c : Unchangingₑᵛ P r) (t : Tmᵛ Γ (Pathsᵛ P [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) where
  staying : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ r [ pI ]I) (Pathsᵛ P [ pFᵛ {r = r [ pI ]I} ]ᵛᵀ)
  staying = t [ pIᵛ ∘ᵛ pFᵛ {r = r [ pI ]I} ]ᵛ staying-type P r c

  open Path-sidesᵛ P {r} {r [ pI ]I} refl staying t refl public

  carried-points : Tmᵛ (Γ ▷Iᵛ) (type-of line [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)
  carried-points = Alongᵛ.composed line {face} {faces} on-line sides base meet

  opaque
    carried-line : Tmᵛ (Γ ▷Iᵛ) (type-of line [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)
    carried-line = carried-points

    carried-line-is : carried-line ≡ω carried-points
    carried-line-is = refl

    line-reached : ∀ {Δ} (τ : Subᵛ Δ (Γ ▷Iᵛ)) (f : face [ ⌊ τ ⌋ˢ ]I ≡ finish) (g : faces [ ⌊ τ ⌋ˢ ,I finish ]I ≡ finish) → carried-line [ τ ]ᵛ refl ≡ω sides [ _,Fᵛ_ {r = faces} (τ ,Iᵛ finish) g ]ᵛ refl
    line-reached τ f g = along-onᵛ line {face} {faces} on-line sides base meet τ f g

  carried : Tmᵛ Γ (Pathsᵛ P [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)
  carried = Result.path carried-line line-reached

-- Composing paths between the same ends
module Join-pathᵛ {Γ : Conᵛ} {i : Nat} (Q : Endsᵛ Γ i) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (Pathsᵛ Q [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (Pathsᵛ Q))
    (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) where
  open Path-sidesᵛ (Q [ pIᵛ ]ₑᵛ) {r} {s} c u a b public

  same-line : line ≡ω over Q [ pIᵛ ]ᴷᵛ
  same-line = congω (over Q [_]ᴷᵛ) (from-partsᵛ pIᵛ)

  joined-points : Tmᵛ (Γ ▷Iᵛ) (type-of (over Q))
  joined-points = comp-inᵛ (over Q) {line} same-line {face} {faces} on-line sides base meet

  opaque
    joined-line : Tmᵛ (Γ ▷Iᵛ) (type-of (over Q))
    joined-line = joined-points

    joined-line-is : joined-line ≡ω joined-points
    joined-line-is = refl

    line-reached : ∀ {Δ} (τ : Subᵛ Δ (Γ ▷Iᵛ)) (f : face [ ⌊ τ ⌋ˢ ]I ≡ finish) (g : faces [ ⌊ τ ⌋ˢ ,I finish ]I ≡ finish) → joined-line [ τ ]ᵛ refl ≡ω sides [ _,Fᵛ_ {r = faces} (τ ,Iᵛ finish) g ]ᵛ refl
    line-reached τ f g = comp-in-onᵛ (over Q) {line} same-line {face} {faces} on-line sides base meet τ f g refl

  joined : Tmᵛ Γ (Pathsᵛ Q)
  joined = Result.path joined-line line-reached
