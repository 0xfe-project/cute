import Cubes.Decisions

module Valued.GluedOnTop (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables
open import Valued.Gluings Variables decisions
open import Valued.GluedType Variables decisions
open import Valued.GluedSides Variables decisions
open import Valued.GluedLine Variables decisions using (top-ofᵛ)
open import Valued.GluedJoined Variables decisions

from-top : (g : Gluingᵛ Γᵛ i) (f : faceᵛ g ≡ finish) {u : Tmᵛ Γᵛ (Gluedᵛ g)} {v : Tmᵛ Γᵛ (type-of (top-ofᵛ g f))} → at-topᵛ g f u ≡ω v → u ≡ω v [ idᵛ ]ᵛ Glued-reachedᵛ g f
from-top g f refl = refl

-- Where the face is reached, a composition is one in the type given there.
module _ {Γ : Conᵛ} {i : Nat} (g : Gluingᵛ Γ i) (f : faceᵛ g ≡ finish) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (Gluedᵛ g [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (Gluedᵛ g))
    (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) where
  private
    module S = Glued-sidesᵛ g {r} {s} c u a b
    onto : Subᵛ Γ (Γ ▷Fᵛ faceᵛ g)
    onto = _,Fᵛ_ {r = faceᵛ g} idᵛ f

  sides-there : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (type-of (top-ofᵛ g f) [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)
  sides-there = u [ idᵛ ]ᵛ congω (_[ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ) (symω (Glued-reachedᵛ g f))

  base-there : Tmᵛ Γ (type-of (top-ofᵛ g f))
  base-there = a [ idᵛ ]ᵛ symω (Glued-reachedᵛ g f)
  sides-same : S.top-sides [ _↑Fᵛ {r = s [ pF ↑I ]I} (onto ↑Iᵛ) ]ᵛ refl ≡ω sides-there
  sides-same = in-place {s = s} {A = Gluedᵛ g [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ} u on-face _ (congω (_[ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ) (symω (Glued-reachedᵛ g f)))
  base-same : S.top-base [ onto ]ᵛ refl ≡ω base-there
  base-same = refl
  same-comp : ∀ {u' a'} → S.top-sides [ _↑Fᵛ {r = s [ pF ↑I ]I} (onto ↑Iᵛ) ]ᵛ refl ≡ω u' → S.top-base [ onto ]ᵛ refl ≡ω a' → (b' : a' [ pFᵛ {r = r} ]ᵛ refl ≡ω u' [ sides-startᵛ {r = r} {s} c ]ᵛ refl) →
    compᵛ (topᵛ g) {r [ pF ]I} {s [ pF ↑I ]I} S.top-line S.top-sides S.top-base S.top-start refl [ onto ]ᵛ refl ≡ω compᵛ (top-ofᵛ g f) {r} {s} c u' a' b' refl
  same-comp refl refl b' = refl
  joined-there : (b' : base-there [ pFᵛ {r = r} ]ᵛ refl ≡ω sides-there [ sides-startᵛ {r = r} {s} c ]ᵛ refl) → joinedᴳ g {r} {s} c u a b ≡ω compᵛ (top-ofᵛ g f) {r} {s} c sides-there base-there b' (Glued-reachedᵛ g f)
  joined-there b' = from-top g f (transω (joinedᴳ-top g {r} {s} c u a b f) (same-comp sides-same base-same b'))
