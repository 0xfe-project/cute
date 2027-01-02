import Cubes.Decisions

module Valued.GluedReturn (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Glued using (glue)
open import Terms.GluedBack using (module Follow; back)
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables using (same-terms; moved-terms)
open import Valued.Equivalences Variables decisions
open import Valued.Gluings Variables decisions
open import Valued.GluedType Variables decisions
open import Valued.Glue Variables decisions
open import Valued.GluedTerms Variables decisions
open import Valued.GluedWhole Variables decisions
open import Valued.GluedSides Variables decisions using (at-topᵛ)
open import Valued.Nearest Variables decisions
open import Valued.Ways Variables decisions
open import Valued.WaysLaws Variables decisions
open import Valued.GluedBack Variables decisions

-- The element below is moved along a replacement of variables.
module _ {Γ Δ : Conᵛ} {i : Nat} (A : Kan Γ i) (y : Tmᵛ Γ (type-of A)) (r o : Int ⌊ Γ ⌋) (T : Kan (Γ ▷Fᵛ o) i) (f : Tmᵛ (Γ ▷Fᵛ o) (Arrowᵛ (type-of T) (type-of A [ pFᵛ {r = o} ]ᵛᵀ)))
    (z : Tmᵛ (Γ ▷Fᵛ o) (type-of (Fibreᴷ T (A [ pFᵛ {r = o} ]ᴷᵛ) f (y [ pFᵛ {r = o} ]ᵛ refl)))) (s : Followᵛ.Staysᵛ A y r o T f z) (σ : Subᵛ Δ Γ) where
  private
    module B = Followᵛ A y r o T f z
    module D = Followᵛ (A [ σ ]ᴷᵛ) (y [ σ ]ᵛ refl) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) (T [ _↑Fᵛ {r = o} σ ]ᴷᵛ) (f [ _↑Fᵛ {r = o} σ ]ᵛ refl) (z [ _↑Fᵛ {r = o} σ ]ᵛ refl)

  below-moved : (s' : D.Staysᵛ) → B.belowᶠ s [ σ ]ᵛ refl ≡ω D.belowᶠ s'
  below-moved s' = transω (moved-terms σ (B.belowᶠ-is s)) (transω
    (compose-moved-to A r o (y [ pFᵛ {r = r} ∘ᵛ pIᵛ ]ᵛ refl) B.wayᵛ y (B.follow-meetingᵛ s) σ refl (way-back-movedᵛ {T = T} {A [ pFᵛ {r = o} ]ᴷᵛ} {f} {y [ pFᵛ {r = o} ]ᵛ refl} z (_↑Fᵛ {r = o} σ)) (D.follow-meetingᵛ s'))
    (symω (D.belowᶠ-is s')))

-- The way stays where the element is one that is taken to y itself.
stays-exactlyᵛ : {Γ : Conᵛ} {A : Kan Γ i} {y : Tmᵛ Γ (type-of A)} {r o : Int ⌊ Γ ⌋} {T : Kan (Γ ▷Fᵛ o) i} {f : Tmᵛ (Γ ▷Fᵛ o) (Arrowᵛ (type-of T) (type-of A [ pFᵛ {r = o} ]ᵛᵀ))}
  {z : Tmᵛ (Γ ▷Fᵛ o) (type-of (Fibreᴷ T (A [ pFᵛ {r = o} ]ᴷᵛ) f (y [ pFᵛ {r = o} ]ᵛ refl)))}
  (x : ∀ {Δ} (σ : Subᵛ Δ (Γ ▷Fᵛ o)) → r [ pF ∘ ⌊ σ ⌋ˢ ]I ≡ finish → Tmᵛ Δ (type-of T [ σ ]ᵛᵀ))
  (h : ∀ {Δ} (σ : Subᵛ Δ (Γ ▷Fᵛ o)) (a : r [ pF ∘ ⌊ σ ⌋ˢ ]I ≡ finish) → callᵛ {T = type-of T [ σ ]ᵛᵀ} {type-of A [ pFᵛ {r = o} ∘ᵛ σ ]ᵛᵀ} (f [ σ ]ᵛ refl) (x σ a) ≡ω y [ pFᵛ {r = o} ∘ᵛ σ ]ᵛ refl) →
  (∀ {Δ} (σ : Subᵛ Δ (Γ ▷Fᵛ o)) (a : r [ pF ∘ ⌊ σ ⌋ˢ ]I ≡ finish) → z [ σ ]ᵛ refl ≡ω exactlyᵛ {T = T [ σ ]ᴷᵛ} {A [ pFᵛ {r = o} ∘ᵛ σ ]ᴷᵛ} {f [ σ ]ᵛ refl} {y [ pFᵛ {r = o} ∘ᵛ σ ]ᵛ refl} (x σ a) (h σ a) refl) →
  Followᵛ.Staysᵛ A y r o T f z
stays-exactlyᵛ {A = A} {y} {o = o} {T = T} {f} {z} x h e = Followᵛ.staysᵛ λ σ k a → way-of-exactᵛ {T = T [ σ ]ᴷᵛ} {A [ pFᵛ {r = o} ∘ᵛ σ ]ᴷᵛ} {f [ σ ]ᵛ refl} {y [ pFᵛ {r = o} ∘ᵛ σ ]ᵛ refl} {z [ σ ]ᵛ refl} {x σ a} {h σ a} (e σ a) k

same-glue : (g : Gluingᵛ Γᵛ i) {t t' : Tmᵛ (Γᵛ ▷Fᵛ faceᵛ g) (type-of (topᵛ g))} {b b' : Tmᵛ Γᵛ (type-of (belowᵛ g))} → t ≡ω t' → b ≡ω b' → (h : Fitsᵛ g t b) (h' : Fitsᵛ g t' b') → glueᵛ g t b h refl ≡ω glueᵛ g t' b' h' refl
same-glue g refl refl h h' = refl

syn-glue-from : (g : Gluingᵛ Γᵛ i) (t : Tmᵛ (Γᵛ ▷Fᵛ faceᵛ g) (type-of (topᵛ g))) (b : Tmᵛ Γᵛ (type-of (belowᵛ g))) (h : Fitsᵛ g t b) {b' : _} → ⌊ b ⌋ᵗ ≡ b' → (h' : _) → ⌊ glueᵛ g t b h refl ⌋ᵗ ≡ glue {g = ⌊ g ⌋ᴳ} ⌊ t ⌋ᵗ b' h' refl
syn-glue-from g t b h refl h' = refl

-- An element of a glued type, made of an element y below and an element on the face whose image has a path to y
module Returnᵛ {Γ : Conᵛ} {i : Nat} (g : Gluingᵛ Γ i) (y : Tmᵛ Γ (type-of (belowᵛ g))) (r : Int ⌊ Γ ⌋) where
  Nearᵛ : Tyᵛ (Γ ▷Fᵛ faceᵛ g) i
  Nearᵛ = type-of (Fibreᴷ (topᵛ g) (belowᵛ g [ pFᵛ {r = faceᵛ g} ]ᴷᵛ) (mapᵛ g) (y [ pFᵛ {r = faceᵛ g} ]ᵛ refl))

  module F (z : Tmᵛ (Γ ▷Fᵛ faceᵛ g) Nearᵛ) = Followᵛ (belowᵛ g) y r (faceᵛ g) (topᵛ g) (mapᵛ g) z

  opaque
    backᵛ : (z : Tmᵛ (Γ ▷Fᵛ faceᵛ g) Nearᵛ) → F.Staysᵛ z → Tmᵛ Γ (Gluedᵛ g)
    backᵛ z s = glueᵛ g (F.topᶠ z) (F.belowᶠ z s) (F.below-onᵛ z s) refl

    backᵛ-is : (z : Tmᵛ (Γ ▷Fᵛ faceᵛ g) Nearᵛ) (s : F.Staysᵛ z) → backᵛ z s ≡ω glueᵛ g (F.topᶠ z) (F.belowᶠ z s) (F.below-onᵛ z s) refl
    backᵛ-is z s = refl

  same-back : {z z' : Tmᵛ (Γ ▷Fᵛ faceᵛ g) Nearᵛ} → z ≡ω z' → (s : F.Staysᵛ z) (s' : F.Staysᵛ z') → backᵛ z s ≡ω backᵛ z' s'
  same-back refl s s' = refl

  syn-back : (z : Tmᵛ (Γ ▷Fᵛ faceᵛ g) Nearᵛ) (s : F.Staysᵛ z) (s' : Follow.Stays ⌊ type-of (belowᵛ g) ⌋ᵀ ⌊ y ⌋ᵗ r (faceᵛ g) ⌊ type-of (topᵛ g) ⌋ᵀ ⌊ mapᵛ g ⌋ᵗ ⌊ z ⌋ᵗ) → ⌊ backᵛ z s ⌋ᵗ ≡ back ⌊ g ⌋ᴳ ⌊ y ⌋ᵗ r ⌊ z ⌋ᵗ s'
  syn-back z s s' = trans (same-terms (backᵛ-is z s)) (syn-glue-from g (F.topᶠ z) (F.belowᶠ z s) (F.below-onᵛ z s) (F.syn-below z s s') (P.below-on s'))
    where module P = Follow ⌊ type-of (belowᵛ g) ⌋ᵀ ⌊ y ⌋ᵗ r (faceᵛ g) ⌊ type-of (topᵛ g) ⌋ᵀ ⌊ mapᵛ g ⌋ᵗ ⌊ z ⌋ᵗ

  -- Where the face is reached, it is the element on the face.
  back-topᵛ : (z : Tmᵛ (Γ ▷Fᵛ faceᵛ g) Nearᵛ) (s : F.Staysᵛ z) (f : faceᵛ g ≡ finish) → at-topᵛ g f (backᵛ z s) ≡ω F.topᶠ z [ _,Fᵛ_ {r = faceᵛ g} idᵛ f ]ᵛ refl
  back-topᵛ z s f = transω (congω (at-topᵛ g f) (backᵛ-is z s)) (glue-reachedᵛ g (F.topᶠ z) (F.belowᶠ z s) (F.below-onᵛ z s) f)

  -- Where r is reached, it is any element with those two parts.
  back-stillᵛ : (z : Tmᵛ (Γ ▷Fᵛ faceᵛ g) Nearᵛ) (s : F.Staysᵛ z) (f : r ≡ finish) (t : Tmᵛ Γ (Gluedᵛ g)) → F.topᶠ z ≡ω on-the-faceᵛ g t → y ≡ω unglueᵛ g t refl → backᵛ z s ≡ω t
  back-stillᵛ z s f t e e' = transω (backᵛ-is z s) (transω (same-glue g e (transω (F.below-still z s idᵛ f) e') (F.below-onᵛ z s) (unglue-reachedᵛ g t)) (glue-unglueᵛ g t))

back-moved : {Γ Δ : Conᵛ} {i : Nat} (g : Gluingᵛ Γ i) (y : Tmᵛ Γ (type-of (belowᵛ g))) (r : Int ⌊ Γ ⌋) (z : Tmᵛ (Γ ▷Fᵛ faceᵛ g) (Returnᵛ.Nearᵛ g y r)) (s : Returnᵛ.F.Staysᵛ g y r z) (σ : Subᵛ Δ Γ)
  (s' : Returnᵛ.F.Staysᵛ (g [ σ ]ᴳᵛ) (y [ σ ]ᵛ refl) (r [ ⌊ σ ⌋ˢ ]I) (z [ _↑Fᵛ {r = faceᵛ g} σ ]ᵛ refl)) →
  Returnᵛ.backᵛ g y r z s [ σ ]ᵛ refl ≡ω Returnᵛ.backᵛ (g [ σ ]ᴳᵛ) (y [ σ ]ᵛ refl) (r [ ⌊ σ ⌋ˢ ]I) (z [ _↑Fᵛ {r = faceᵛ g} σ ]ᵛ refl) s'
back-moved g y r z s σ s' = transω (moved-terms σ (Returnᵛ.backᵛ-is g y r z s)) (transω (same-glue (g [ σ ]ᴳᵛ) refl (below-moved (belowᵛ g) y r (faceᵛ g) (topᵛ g) (mapᵛ g) z s σ s') _ _) (symω (Returnᵛ.backᵛ-is (g [ σ ]ᴳᵛ) (y [ σ ]ᵛ refl) (r [ ⌊ σ ⌋ˢ ]I) (z [ _↑Fᵛ {r = faceᵛ g} σ ]ᵛ refl) s')))
