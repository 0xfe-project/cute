import Cubes.Decisions

module Valued.GluedLaws (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Terms.Gluing using (Gluing; face; on; under; map; _[_]ᴳ)
open import Syntax.Glued
open import Cubes.Base Variables hiding (says)
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Cubes Variables
open import Valued.Described Variables
open import Valued.Operations Variables using (along; along-same)
open import Valued.Equivalences Variables decisions
open import Valued.Gluings Variables decisions
open import Valued.GluedValues Variables decisions
open import Valued.GluedType Variables decisions
open import Valued.Gluing Variables decisions
open import Valued.Glue Variables decisions
open import Valued.GluedTerms Variables decisions
open import Valued.GluedCubes Variables decisions
open import Valued.Terms Variables
open import Valued.Joins Variables using (moved-terms)
open import Terms.Equivalences using (call)
open Decisions decisions


-- A term given by values, over a cube
over-cube : (A : Tyᵛ (yoᵛ Ψ) i) (t : Tm (cube Ψ) ⌊ A ⌋ᵀ) (v : Values A t) (s : Values-shift A t v) → valued A t v s ≡ω tmᵛ A t (v Ψ idᵛ)
over-cube {Ψ = Ψ} A t v s = transω (symω (tm-at A (valued A t v s))) (same-value-terms A t (at-valued A t v s idᵛ))

opaque
  unfolding value-of below-values bare-below

  below-at : (g : Gluingᵛ (yoᵛ Ψ) i) (t : Tmᵛ (yoᵛ Ψ) (Gluedᵛ g)) →
    bare-below g t ≡ω tmᵛ (type-of (belowᵛ g)) (unglued g ⌊ t ⌋ᵗ) (unglued-value g (decide Ψ (faceᵛ g)) ⌊ t ⌋ᵗ (value-of g t))
  below-at g t = over-cube (type-of (belowᵛ g)) (unglued g ⌊ t ⌋ᵗ) (below-values g t) (below-values-shift g t)

opaque
  unfolding element glued-values bare-glue

  glue-at : (g : Gluingᵛ (yoᵛ Ψ) i) (t : Tmᵛ (yoᵛ Ψ ▷Fᵛ faceᵛ g) (type-of (topᵛ g))) (b : Tmᵛ (yoᵛ Ψ) (type-of (belowᵛ g))) (h : Fitsᵛ g t b) →
    bare-glue g t b h ≡ω element g (stuck g t b h) (glued-value g t b h (decide Ψ (faceᵛ g)))
  glue-at g t b h = over-cube (Gluedᵛ g) (stuck g t b h) (glued-values g t b h) (glued-values-shift g t b h)

-- Below, an element that is glued gives back the element it was made from.
value-below-glue : (g : Gluingᵛ (yoᵛ Ψ) i) (t : Tmᵛ (yoᵛ Ψ ▷Fᵛ faceᵛ g) (type-of (topᵛ g))) (b : Tmᵛ (yoᵛ Ψ) (type-of (belowᵛ g))) (h : Fitsᵛ g t b) (d : Reached? (faceᵛ g)) →
  unglued-value g d (stuck g t b h) (glued-value g t b h d) ≡ atᵛ (type-of (belowᵛ g)) b
value-below-glue g t b h (is-reached f) = along-same (type-of (belowᵛ g)) (called g (stuck g t b h) id f (on-face-value g t b h id f)) b (placed-fits g t b h id f) (called-is g (stuck g t b h) id f (on-face-value g t b h id f)) refl
value-below-glue g t b h (not-reached n) = refl

cube-below-glue : (g : Gluingᵛ (yoᵛ Ψ) i) (t : Tmᵛ (yoᵛ Ψ ▷Fᵛ faceᵛ g) (type-of (topᵛ g))) (b : Tmᵛ (yoᵛ Ψ) (type-of (belowᵛ g))) (h : Fitsᵛ g t b) → bare-below g (bare-glue g t b h) ≡ω b
cube-below-glue {Ψ = Ψ} g t b h = transω (congω (bare-below g) (glue-at g t b h)) (transω (below-at g (element g (stuck g t b h) (glued-value g t b h (decide Ψ (faceᵛ g)))))
  (transω (same-value-terms (type-of (belowᵛ g)) ⌊ b ⌋ᵗ (trans (cong (unglued-value g (decide Ψ (faceᵛ g)) (stuck g t b h)) (value-element g (stuck g t b h) (glued-value g t b h (decide Ψ (faceᵛ g)))))
    (value-below-glue g t b h (decide Ψ (faceᵛ g))))) (tm-at (type-of (belowᵛ g)) b)))

-- On the face, an element that is glued is the element given there.
value-glue-reached : (g : Gluingᵛ (yoᵛ Ψ) i) (t : Tmᵛ (yoᵛ Ψ ▷Fᵛ faceᵛ g) (type-of (topᵛ g))) (b : Tmᵛ (yoᵛ Ψ) (type-of (belowᵛ g))) (h : Fitsᵛ g t b) (f : faceᵛ g ≡ finish) (d : Reached? (faceᵛ g)) →
  carry₀ (λ X _ → X) (glued-value g t b h d) (reached-value g f d (stuck g t b h)) ≡ on-face-value g t b h id f
value-glue-reached g t b h f (is-reached f') = refl
value-glue-reached g t b h f (not-reached n) = nothing-equal (n f)

cube-glue-reached : (g : Gluingᵛ (yoᵛ Ψ) i) (t : Tmᵛ (yoᵛ Ψ ▷Fᵛ faceᵛ g) (type-of (topᵛ g))) (b : Tmᵛ (yoᵛ Ψ) (type-of (belowᵛ g))) (h : Fitsᵛ g t b) (f : faceᵛ g ≡ finish) →
  bare-glue g t b h [ idᵛ ]ᵛ symω (Glued-reachedᵛ g f) ≡ω placed g t id f
cube-glue-reached {Ψ = Ψ} g t b h f = transω (congω (λ (u : Tmᵛ (yoᵛ Ψ) (Gluedᵛ g)) → u [ idᵛ ]ᵛ symω (Glued-reachedᵛ g f)) (glue-at g t b h))
  (transω (element-reached g f (stuck g t b h) (glued-value g t b h (decide Ψ (faceᵛ g))))
  (transω (same-value-terms (type-of (top-at g id f)) (on-top g (stuck g t b h) id f) (value-glue-reached g t b h f (decide Ψ (faceᵛ g)))) (tm-along (type-of (top-at g id f)) (placed g t id f) (placed-is g t b h id f))))

-- On the face, the element below is what the map gives.
value-called : (g : Gluingᵛ (yoᵛ Ψ) i) (t : Tm (cube Ψ) (Glued ⌊ g ⌋ᴳ)) (f : faceᵛ g ≡ finish) (d : Reached? (faceᵛ g)) (v : ValueAt g d t) →
  called g t id f (carry₀ (λ X _ → X) v (reached-value g f d t)) ≡ω tmᵛ (type-of (belowᵛ g)) (unglued g t) (unglued-value g d t v)
value-called g t f (is-reached f') v = symω (tm-along (type-of (belowᵛ g)) (called g t id f v) (called-is g t id f v))
value-called g t f (not-reached n) v = nothing-from-ω (n f)
  where
  nothing-from-ω : {A : Setω} {x y : A} → ⊥ᵖ → x ≡ω y
  nothing-from-ω ()

opaque
  unfolding called

  cube-below-reached : (g : Gluingᵛ (yoᵛ Ψ) i) (t : Tmᵛ (yoᵛ Ψ) (Gluedᵛ g)) (f : faceᵛ g ≡ finish) →
    callᵛ {Γᵛ = yoᵛ Ψ} {T = type-of (top-at {Ψ = Ψ} g {Φ = Ψ} id f)} {B = type-of (belowᵛ g)} (map-at {Ψ = Ψ} g {Φ = Ψ} id f) (t [ idᵛ ]ᵛ symω (Glued-reachedᵛ g f)) ≡ω bare-below g t
  cube-below-reached {Ψ = Ψ} g t f = transω (congω (callᵛ {Γᵛ = yoᵛ Ψ} {T = type-of (top-at {Ψ = Ψ} g {Φ = Ψ} id f)} {B = type-of (belowᵛ g)} (map-at {Ψ = Ψ} g {Φ = Ψ} id f))
      (transω (congω (λ (u : Tmᵛ (yoᵛ Ψ) (Gluedᵛ g)) → u [ idᵛ ]ᵛ symω (Glued-reachedᵛ g f)) (symω (element-value g t))) (element-reached g f ⌊ t ⌋ᵗ (value-of g t))))
    (transω (value-called g ⌊ t ⌋ᵗ f (decide Ψ (faceᵛ g)) (value-of g t)) (symω (below-at g t)))
