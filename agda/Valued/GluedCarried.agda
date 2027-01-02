import Cubes.Decisions

module Valued.GluedCarried (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Always
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables using (same-terms; moved-terms)
open import Valued.Equivalences Variables decisions
open import Valued.Gluings Variables decisions
open import Valued.GluedType Variables decisions
open import Valued.GluedTerms Variables decisions
open import Valued.GluedWhole Variables decisions
open import Valued.GluedSides Variables decisions using (at-topᵛ)
open import Valued.Ways Variables decisions
open import Valued.GluedLine Variables decisions
open import Valued.GluedMove Variables decisions
open import Valued.GluedOrigins Variables decisions

-- The two parts of an element whose glued type is only known to be equal to another
on-the-face-of : (h : Gluingᵛ Γᵛ i) {X : Tyᵛ Γᵛ i} (t : Tmᵛ Γᵛ X) (e : Gluedᵛ h ≡ω X) → at-topᵛ (h [ pFᵛ {r = faceᵛ h} ]ᴳᵛ) on-face (t [ pFᵛ {r = faceᵛ h} ]ᵛ congω (_[ pFᵛ {r = faceᵛ h} ]ᵛᵀ) e) ≡ω on-the-faceᵛ h (t [ idᵛ ]ᵛ e)
on-the-face-of h t refl = refl
-- What an element of a glued type is carried to, once the element on the face is known
module Carriedᵛ {Γ : Conᵛ} {i : Nat} (g : Gluingᵛ (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) (c : Unchangingᴳᵛ g r) (t : Tmᵛ Γ (Gluedᵛ (g [ ⟨ start ⟩Iᵛ ]ᴳᵛ))) where
  module O = Originsᵛ g r c t
  open O.L using (g₁; o; T; middleᵛ) public
  module R = Movedᵛ g₁ middleᵛ r o O.stayed-onᵛ O.moved-onᵛ O.origins-fitᵛ

  module _ (l : R.Liftᵛ) where
    -- It is the given element where the line stays the same.
    carried-stillᵛ : (a : r ≡ finish) → R.resultᵛ l ≡ω O.L.here idᵛ a finish
    carried-stillᵛ a = R.result-stillᵛ l a (O.L.here idᵛ a finish)
      (transω (O.stayedᵛ[] O.first-place (cong (_[ pF ]I) on-face) on-face (furtherᵛ g₁ r idᵛ (cong (_[ pF ]I) a)))
        (transω (O.stayedᵛ-is (pFᵛ {r = faceᵛ g₁}) on-face (cong (_[ pF ]I) a)) (on-the-face-of g₁ t (glued-same c idᵛ a finish start))))
      (transω (O.L.middle-stillᵛ idᵛ a) (O.L.still-line-at idᵛ a finish))
    -- Where the face is reached on the whole line, it is carried in the types given there.
    carried-topᵛ : (w : faceᵛ g ≡ finish) (k : Unchangingᵛ (top-ofᵛ g w) r) →
      at-topᵛ g₁ (cong (_[ ⟨ finish ⟩I ]I) w) (R.resultᵛ l) ≡ω transpᵛ (top-ofᵛ g w) r k (at-topᵛ (g [ ⟨ start ⟩Iᵛ ]ᴳᵛ) (cong (_[ ⟨ start ⟩I ]I) w) t) refl
    carried-topᵛ w k = transω (R.result-topᵛ l (cong (_[ ⟨ finish ⟩I ]I) w) (always-reached w))
      (transω (O.movedᵛ[] O.second-place (cong (_[ pF ]I) on-face) on-face (furtherᵛ g₁ o (_,Fᵛ_ {r = faceᵛ g₁} idᵛ (cong (_[ ⟨ finish ⟩I ]I) w)) (always-reached w)))
        (transω (O.movedᵛ-is idᵛ (cong (_[ ⟨ finish ⟩I ]I) w) (always-reached w))
          (moved-terms (_,Fᵛ_ {r = o} idᵛ (always-reached w)) (forth-finishᵛ T (r [ pF ]I) O.L.T-unchanging O.L.top-start))))
