import Cubes.Decisions

module Valued.TypeMove (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Agda.Primitive using (Propω)
open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Terms.Agreeing
open import Terms.GluedMove using (Fit; module Moved)
open import Terms.TypeMove using (Extending; module Extended)
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Functions Variables
open import Valued.Moves Variables
open import Valued.Joins Variables using (same-terms; moved-terms)
open import Valued.Covering Variables decisions using (on-both-terms)
open import Valued.Agreeing Variables
open import Valued.JoinedFaces Variables decisions
open import Valued.Equivalences Variables decisions
open import Valued.Gluings Variables decisions
open import Valued.Nearest Variables decisions
open import Valued.GluedMove Variables decisions

module _ {Γ : Conᵛ} {i : Nat} (h : Gluingᵛ Γ i) where
  image-ofᵛ : ∀ {Δ} (σ : Subᵛ Δ (Γ ▷Fᵛ faceᵛ h)) → Tmᵛ Δ (type-of (topᵛ h) [ σ ]ᵛᵀ) → Tmᵛ Δ (type-of (belowᵛ h) [ pFᵛ {r = faceᵛ h} ∘ᵛ σ ]ᵛᵀ)
  image-ofᵛ σ = callᵛ {T = type-of (topᵛ h) [ σ ]ᵛᵀ} {type-of (belowᵛ h) [ pFᵛ {r = faceᵛ h} ∘ᵛ σ ]ᵛᵀ} (mapᵛ h [ σ ]ᵛ refl)

  Fibre-ofᵛ : Tmᵛ (Γ ▷Fᵛ faceᵛ h) (type-of (belowᵛ h) [ pFᵛ {r = faceᵛ h} ]ᵛᵀ) → Kan (Γ ▷Fᵛ faceᵛ h) i
  Fibre-ofᵛ y = Fibreᴷ (topᵛ h) (belowᵛ h [ pFᵛ {r = faceᵛ h} ]ᴷᵛ) (mapᵛ h) y

-- The map on the face lets an element that is given on a further face, together with its image, be extended to the whole.
record Extendingᵛ {Γ : Conᵛ} {i : Nat} (h : Gluingᵛ Γ i) : Setω₁ where
  constructor extendingᵛ
  field
    extendᵛ : (w : Int ⌊ Γ ▷Fᵛ faceᵛ h ⌋) (y : Tmᵛ (Γ ▷Fᵛ faceᵛ h) (type-of (belowᵛ h) [ pFᵛ {r = faceᵛ h} ]ᵛᵀ)) (x : Tmᵛ (Γ ▷Fᵛ faceᵛ h ▷Fᵛ w) (type-of (topᵛ h) [ pFᵛ {r = w} ]ᵛᵀ)) →
      image-ofᵛ h (pFᵛ {r = w}) x ≡ω y [ pFᵛ {r = w} ]ᵛ refl → Tmᵛ (Γ ▷Fᵛ faceᵛ h) (type-of (Fibre-ofᵛ h y))
    extend-onᵛ : (w : Int ⌊ Γ ▷Fᵛ faceᵛ h ⌋) (y : Tmᵛ (Γ ▷Fᵛ faceᵛ h) (type-of (belowᵛ h) [ pFᵛ {r = faceᵛ h} ]ᵛᵀ)) (x : Tmᵛ (Γ ▷Fᵛ faceᵛ h ▷Fᵛ w) (type-of (topᵛ h) [ pFᵛ {r = w} ]ᵛᵀ))
      (k : image-ofᵛ h (pFᵛ {r = w}) x ≡ω y [ pFᵛ {r = w} ]ᵛ refl) {Δ : Conᵛ} (σ : Subᵛ Δ (Γ ▷Fᵛ faceᵛ h)) (f : w [ ⌊ σ ⌋ˢ ]I ≡ finish) → extendᵛ w y x k [ σ ]ᵛ refl ≡ω
        exactlyᵛ {T = topᵛ h [ σ ]ᴷᵛ} {belowᵛ h [ pFᵛ {r = faceᵛ h} ∘ᵛ σ ]ᴷᵛ} {mapᵛ h [ σ ]ᵛ refl} {y [ σ ]ᵛ refl} (x [ _,Fᵛ_ {r = w} σ f ]ᵛ refl) (moved-terms (_,Fᵛ_ {r = w} σ f) k) refl
open Extendingᵛ public
-- The element on the face, from the elements that are known there
module Extendedᵛ {Γ : Conᵛ} {i : Nat} (h : Gluingᵛ Γ i) (e : Extendingᵛ h) (y : Tmᵛ Γ (type-of (belowᵛ h))) (r o : Int ⌊ Γ ⌋) (u : On-further h r) (v : On-further h o) (w : Fitᵛ h y r o u v) where
  open Movedᵛ h y r o u v w public

  either : Int ⌊ Γ ▷Fᵛ faceᵛ h ⌋
  either = (r ∪ o) [ pF ]I

  module K = Joinedᵛ (type-of (topᵛ h)) (r [ pF ]I) (o [ pF ]I) u v (Fitᵛ.agreed w)

  y-there : Tmᵛ (Γ ▷Fᵛ faceᵛ h) (type-of (belowᵛ h) [ pFᵛ {r = faceᵛ h} ]ᵛᵀ)
  y-there = y [ pFᵛ {r = faceᵛ h} ]ᵛ refl

  first-side : Subᵛ (Γ ▷Fᵛ faceᵛ h ▷Fᵛ either ▷Fᵛ r [ pF ∘ pF ]I) (Γ ▷Fᵛ faceᵛ h)
  first-side = pFᵛ {r = either} ∘ᵛ pFᵛ {r = r [ pF ∘ pF ]I}

  second-side : Subᵛ (Γ ▷Fᵛ faceᵛ h ▷Fᵛ either ▷Fᵛ o [ pF ∘ pF ]I) (Γ ▷Fᵛ faceᵛ h)
  second-side = pFᵛ {r = either} ∘ᵛ pFᵛ {r = o [ pF ∘ pF ]I}

  known-imageᵛ : image-ofᵛ h (pFᵛ {r = either}) K.joinedᵛ ≡ω y-there [ pFᵛ {r = either} ]ᵛ refl
  known-imageᵛ = on-both-terms {r = r [ pF ∘ pF ]I} {o [ pF ∘ pF ]I} on-face
    (transω (congω (image-ofᵛ h first-side) (K.joined-firstᵛ first-side (cong (_[ pF ]I) on-face) on-face)) (moved-terms (furtherᵛ h r first-side on-face) (Fitᵛ.first-image w)))
    (transω (congω (image-ofᵛ h second-side) (K.joined-secondᵛ second-side (cong (_[ pF ]I) on-face) on-face)) (moved-terms (furtherᵛ h o second-side on-face) (Fitᵛ.second-image w)))
  extended-term : Tmᵛ (Γ ▷Fᵛ faceᵛ h) (type-of Reachingᴷ)
  extended-term = extendᵛ e either y-there K.joinedᵛ known-imageᵛ

  extended-first : ∀ {Δ} (σ : Subᵛ Δ (Γ ▷Fᵛ faceᵛ h)) (a : r [ pF ∘ ⌊ σ ⌋ˢ ]I ≡ finish) → extended-term [ σ ]ᵛ refl ≡ω first-knownᵛ [ furtherᵛ h r σ a ]ᵛ refl
  extended-first σ a = transω (extend-onᵛ e either y-there K.joinedᵛ known-imageᵛ σ (cong (_∪ o [ pF ∘ ⌊ σ ⌋ˢ ]I) a))
    (same-exactlyᵛ {T = topᵛ h [ σ ]ᴷᵛ} {belowᵛ h [ pFᵛ {r = faceᵛ h} ∘ᵛ σ ]ᴷᵛ} {mapᵛ h [ σ ]ᵛ refl} {y-there [ σ ]ᵛ refl} (K.joined-firstᵛ σ (cong (_∪ o [ pF ∘ ⌊ σ ⌋ˢ ]I) a) a)
      (moved-terms (_,Fᵛ_ {r = either} σ (cong (_∪ o [ pF ∘ ⌊ σ ⌋ˢ ]I) a)) known-imageᵛ) (moved-terms (furtherᵛ h r σ a) (Fitᵛ.first-image w)))

  extended-second : ∀ {Δ} (σ : Subᵛ Δ (Γ ▷Fᵛ faceᵛ h)) (b : o [ pF ∘ ⌊ σ ⌋ˢ ]I ≡ finish) → extended-term [ σ ]ᵛ refl ≡ω second-knownᵛ [ furtherᵛ h o σ b ]ᵛ refl
  extended-second σ b = transω (extend-onᵛ e either y-there K.joinedᵛ known-imageᵛ σ (cong (r [ pF ∘ ⌊ σ ⌋ˢ ]I ∪_) b))
    (same-exactlyᵛ {T = topᵛ h [ σ ]ᴷᵛ} {belowᵛ h [ pFᵛ {r = faceᵛ h} ∘ᵛ σ ]ᴷᵛ} {mapᵛ h [ σ ]ᵛ refl} {y-there [ σ ]ᵛ refl} (K.joined-secondᵛ σ (cong (r [ pF ∘ ⌊ σ ⌋ˢ ]I ∪_) b) b)
      (moved-terms (_,Fᵛ_ {r = either} σ (cong (r [ pF ∘ ⌊ σ ⌋ˢ ]I ∪_) b)) known-imageᵛ) (moved-terms (furtherᵛ h o σ b) (Fitᵛ.second-image w)))

  extendedᵛ : Liftᵛ
  extendedᵛ = liftᵛ extended-term extended-first extended-second
