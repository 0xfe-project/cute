import Cubes.Decisions

module Valued.GluedJoined (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Syntax.Glued
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables
open import Valued.Gluings Variables decisions
open import Valued.GluedType Variables decisions
open import Valued.GluedSides Variables decisions
import Valued.GluedJoin
module Join = Valued.GluedJoin Variables decisions

-- The composition in a glued type, known only by its laws
module _ {Γ : Conᵛ} {i : Nat} (g : Gluingᵛ Γ i) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (Gluedᵛ g [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (Gluedᵛ g))
    (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) where
  private module S = Glued-sidesᵛ g {r} {s} c u a b

  opaque
    joinedᴳ : Tmᵛ Γ (Gluedᵛ g)
    joinedᴳ = S.joined

    joinedᴳ-is : joinedᴳ ≡ω S.joined
    joinedᴳ-is = refl

  joinedᴳ-term : (b' : ⌊ a ⌋ᵗ [ pF {r = r} ] refl ≡ ⌊ u ⌋ᵗ [ sides-start c ] refl) → ⌊ joinedᴳ ⌋ᵗ ≡ comp {A = Glued ⌊ g ⌋ᴳ} {r} {s} c ⌊ u ⌋ᵗ ⌊ a ⌋ᵗ b' refl
  joinedᴳ-term b' = trans (same-terms joinedᴳ-is) (Join.joined-syn g {r} {s} c u a b b')

  joinedᴳ-reached : (f : r ≡ finish) → joinedᴳ ≡ω u [ sides-finishᵛ {r = r} {s} c f ]ᵛ refl
  joinedᴳ-reached f = transω joinedᴳ-is (Join.joined-reached g {r} {s} c u a b f)

  joinedᴳ-top : (f : faceᵛ g ≡ finish) → at-topᵛ g f joinedᴳ ≡ω compᵛ (topᵛ g) {r [ pF ]I} {s [ pF ↑I ]I} S.top-line S.top-sides S.top-base S.top-start refl [ _,Fᵛ_ {r = faceᵛ g} idᵛ f ]ᵛ refl
  joinedᴳ-top f = transω (congω (at-topᵛ g f) joinedᴳ-is) (transω (Join.joined-top g {r} {s} c u a b f) (moved-terms (_,Fᵛ_ {r = faceᵛ g} idᵛ f) (Join.top-is g {r} {s} c u a b)))

opaque
  unfolding joinedᴳ

  joinedᴳ-moved : {Γ Δ : Conᵛ} {i : Nat} (g : Gluingᵛ Γ i) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (Gluedᵛ g [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (Gluedᵛ g))
    (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) (σ : Subᵛ Δ Γ) (b' : a [ σ ∘ᵛ pFᵛ {r = r [ ⌊ σ ⌋ˢ ]I} ]ᵛ refl ≡ω u [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ∘ᵛ sides-startᵛ {r = r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) ]ᵛ refl) →
    joinedᴳ g {r} {s} c u a b [ σ ]ᵛ refl ≡ω joinedᴳ (g [ σ ]ᴳᵛ) {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (a [ σ ]ᵛ refl) b'
  joinedᴳ-moved g {r} {s} c u a b σ b' = Join.joined-moved g {r} {s} c u a b σ
