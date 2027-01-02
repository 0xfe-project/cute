import Cubes.Decisions

module Valued.PathResults (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Terms.EndFaces
open import Syntax.Kan
import Terms.CarriedPaths
import Terms.PathSides
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Paths Variables
open import Valued.Moves Variables
open import Valued.Joins Variables using (same-terms; moved-terms; sides-startᵛ; sides-finishᵛ)
open import Valued.Ends Variables decisions
open import Valued.PathSides Variables decisions
open import Valued.Along Variables decisions using (module Alongᵛ)
open import Valued.Changed Variables decisions

same-along : (Q : Endsᵛ Δᵛ i) {w w' : Tmᵛ (Δᵛ ▷Iᵛ) (type-of (over Q))} (e : (k : Int ⌊ Δᵛ ⌋) (h : at-ends k ≡ finish) → w [ ⟨ k ⟩Iᵛ ]ᵛ refl ≡ω ends Q k h)
  (e' : (k : Int ⌊ Δᵛ ⌋) (h : at-ends k ≡ finish) → w' [ ⟨ k ⟩Iᵛ ]ᵛ refl ≡ω ends Q k h) → w ≡ω w' → along-ends Q w e ≡ω along-ends Q w' e'
same-along Q e e' refl = refl

along-again : (Q : Endsᵛ Δᵛ i) (v : Tmᵛ Δᵛ (Pathsᵛ Q)) {w : Tmᵛ (Δᵛ ▷Iᵛ) (type-of (over Q))} (e : (k : Int ⌊ Δᵛ ⌋) (h : at-ends k ≡ finish) → w [ ⟨ k ⟩Iᵛ ]ᵛ refl ≡ω ends Q k h) →
  w ≡ω at (Q [ pIᵛ ]ₑᵛ) (v [ pIᵛ ]ᵛ refl) qI → along-ends Q w e ≡ω v
along-again Q v e refl = Pathηᵛ {A = type-of (over Q)} {left Q} {right Q} {v}

module _ {Γ : Conᵛ} {i : Nat} (P : Endsᵛ (Γ ▷Iᵛ) i) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (Pathsᵛ P [ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (Pathsᵛ P [ ⟨ start ⟩Iᵛ ]ᵛᵀ))
    (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) where
  module Here = Path-sidesᵛ P {r} {s} c u a b
  module Plain = Terms.PathSides.Path-sides (plain-ends P) {r} {s} c ⌊ u ⌋ᵗ ⌊ a ⌋ᵗ (same-terms b)

  opaque
    unfolding Path-sidesᵛ.side-at Terms.PathSides.Path-sides.side-at

    syn-side-at : ∀ {Δ} (σ : Subᵛ Δ (Γ ▷Iᵛ)) (k : Int ⌊ Δ ⌋) (h : or-ends (s [ ⌊ σ ⌋ˢ ]I) k ≡ finish) → ⌊ Here.side-at σ k h ⌋ᵗ ≡ Plain.side-at ⌊ σ ⌋ˢ k h
    syn-side-at σ k h = syn-side (P [ σ ]ₑᵛ) (s [ ⌊ σ ⌋ˢ ]I) (u [ _↑Fᵛ {r = s} σ ]ᵛ refl) k h

  opaque
    unfolding Path-sidesᵛ.sides Terms.PathSides.Path-sides.sides

    syn-sides : ⌊ Here.sides ⌋ᵗ ≡ Plain.sides
    syn-sides = syn-side-at (Here.past ∘ᵛ pFᵛ {r = Here.faces}) (qI [ pI ∘ pF ]I) on-face

  -- Where the face is reached, the result is the path that is given there.
  module _ (w : Tmᵛ (Γ ▷Iᵛ) (type-of Here.line [ ⟨ finish ⟩Iᵛ ]ᵛᵀ))
      (reached : ∀ {Δ} (τ : Subᵛ Δ (Γ ▷Iᵛ)) (f : Here.face [ ⌊ τ ⌋ˢ ]I ≡ finish) (g : Here.faces [ ⌊ τ ⌋ˢ ,I finish ]I ≡ finish) → w [ τ ]ᵛ refl ≡ω Here.sides [ _,Fᵛ_ {r = Here.faces} (τ ,Iᵛ finish) g ]ᵛ refl)
      (f : r ≡ finish) where
    private
      everywhere : s [ pI ,I finish ]I ≡ finish
      everywhere = trans (cong (_[ pI ,I finish ]I) c) (cong (_[ pI ]I) f)

    given : Tmᵛ Γ (Pathsᵛ P [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)
    given = u [ sides-finishᵛ {r = r} {s} c f ]ᵛ refl

    line-given : w ≡ω at (P [ pIᵛ ,Iᵛ finish ]ₑᵛ) (given [ pIᵛ ]ᵛ refl) qI
    line-given = transω (Here.Result.line-side w reached idᵛ (or-reached qI (cong (_[ pI ]I) f)) (or-reached qI everywhere))
      (transω (Here.side-at-is (pIᵛ ,Iᵛ finish) qI (or-reached qI everywhere))
        (side-path (P [ pIᵛ ,Iᵛ finish ]ₑᵛ) (s [ pI ,I finish ]I) (u [ _↑Fᵛ {r = s} (pIᵛ ,Iᵛ finish) ]ᵛ refl) qI (or-reached qI everywhere) everywhere))

    path-reached : Here.Result.path w reached ≡ω given
    path-reached = along-again (P [ ⟨ finish ⟩Iᵛ ]ₑᵛ) given (Here.Result.at-end w reached) line-given

  module _ {Δ : Conᵛ} (σ : Subᵛ Δ Γ) where
    module After = Path-sidesᵛ (P [ σ ↑Iᵛ ]ₑᵛ) {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (a [ σ ]ᵛ refl) (moved-terms (_↑Fᵛ {r = r} σ) b)

    opaque
      unfolding Path-sidesᵛ.side-at

      side-moved : ∀ {Θ} (τ : Subᵛ Θ (Δ ▷Iᵛ)) (k : Int ⌊ Θ ⌋) (h : or-ends (s [ (⌊ σ ⌋ˢ ↑I) ∘ ⌊ τ ⌋ˢ ]I) k ≡ finish) → Here.side-at ((σ ↑Iᵛ) ∘ᵛ τ) k h ≡ω After.side-at τ k h
      side-moved τ k h = refl

    at-moved : ∀ {Θ} (τ : Subᵛ Θ (Δ ▷Iᵛ ▷Iᵛ)) (g : After.faces [ ⌊ τ ⌋ˢ ]I ≡ finish) → Here.sides [ _,Fᵛ_ {r = Here.faces} ((σ ↑Iᵛ ↑Iᵛ) ∘ᵛ τ) g ]ᵛ refl ≡ω After.sides [ _,Fᵛ_ {r = After.faces} τ g ]ᵛ refl
    at-moved τ g = transω (Here.sides-at ((σ ↑Iᵛ ↑Iᵛ) ∘ᵛ τ) g) (transω (side-moved (After.past ∘ᵛ τ) (qI [ pI ∘ ⌊ τ ⌋ˢ ]I) g) (symω (After.sides-at τ g)))

    base-moved : Here.base [ σ ↑Iᵛ ]ᵛ refl ≡ω After.base
    base-moved = refl

    composed-moved : Alongᵛ.composed Here.line {Here.face} {Here.faces} Here.on-line Here.sides Here.base Here.meet [ σ ↑Iᵛ ]ᵛ refl ≡ω Alongᵛ.composed After.line {After.face} {After.faces} After.on-line After.sides After.base After.meet
    composed-moved = along-changed (σ ↑Iᵛ) {Here.face} {Here.faces} Here.on-line Here.line Here.sides Here.base Here.meet After.sides After.base After.meet at-moved base-moved
