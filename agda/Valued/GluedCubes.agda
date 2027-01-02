import Cubes.Decisions

module Valued.GluedCubes (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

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
open import Valued.Operations Variables using (along)
open import Valued.Equivalences Variables decisions
open import Valued.Gluings Variables decisions
open import Valued.GluedValues Variables decisions
open import Valued.GluedType Variables decisions
open import Valued.Gluing Variables decisions
open import Valued.Glue Variables decisions
open import Valued.GluedTerms Variables decisions
open import Valued.Terms Variables
open Decisions decisions

module _ (g : Gluingᵛ (yoᵛ Ψ) i) where
  opaque
    unfolding Gluedᵛ

    -- An element of a glued type over a cube, and what its value is
    element : (t : Tm (cube Ψ) (Glued ⌊ g ⌋ᴳ)) → ValueAt g (decide Ψ (faceᵛ g)) t → Tmᵛ (yoᵛ Ψ) (Gluedᵛ g)
    element t v = tmᵛ (Gluedᵛ g) t v

    value-of : (t : Tmᵛ (yoᵛ Ψ) (Gluedᵛ g)) → ValueAt g (decide Ψ (faceᵛ g)) ⌊ t ⌋ᵗ
    value-of t = atᵛ (Gluedᵛ g) t

    syn-element : {t : Tm (cube Ψ) (Glued ⌊ g ⌋ᴳ)} {v : ValueAt g (decide Ψ (faceᵛ g)) t} → ⌊ element t v ⌋ᵗ ≡ t
    syn-element = refl

    element-value : (t : Tmᵛ (yoᵛ Ψ) (Gluedᵛ g)) → element ⌊ t ⌋ᵗ (value-of t) ≡ω t
    element-value t = tm-at (Gluedᵛ g) t

    element-reached : (f : faceᵛ g ≡ finish) (t : Tm (cube Ψ) (Glued ⌊ g ⌋ᴳ)) (v : ValueAt g (decide Ψ (faceᵛ g)) t) →
      element t v [ idᵛ ]ᵛ symω (Glued-reachedᵛ g f) ≡ω tmᵛ (type-of (top-at g id f)) (on-top g t id f) (carry₀ (λ X _ → X) v (reached-value g f (decide Ψ (faceᵛ g)) t))
    element-reached f t v = seen-in {A = Gluedᵛ g} {type-of (top-at g id f)} (Glued-reachedᵛ g f) {t} v (reached-value g f (decide Ψ (faceᵛ g)) t)
  {-# REWRITE syn-element #-}

  opaque
    unfolding value-of

    value-element : (t : Tm (cube Ψ) (Glued ⌊ g ⌋ᴳ)) (v : ValueAt g (decide Ψ (faceᵛ g)) t) → value-of (element t v) ≡ v
    value-element t v = at-tm {A = Gluedᵛ g}

opaque
  unfolding value-of

  value-moved : (g : Gluingᵛ (yoᵛ Ψ) i) (t : Tmᵛ (yoᵛ Ψ) (Gluedᵛ g)) (δ : Φ ⇒ Ψ) →
    shift-value g (decide Ψ (faceᵛ g)) ⌊ t ⌋ᵗ (value-of g t) δ (decide Φ (faceᵛ g [ δ ]I)) ≡ value-of (g [ onᵛ δ ]ᴳᵛ) (t [ onᵛ δ ]ᵛ refl)
  value-moved g t δ = at-shift t δ
