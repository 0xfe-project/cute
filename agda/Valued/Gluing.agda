import Cubes.Decisions

module Valued.Gluing (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Terms.Equivalences using (call)
open import Terms.Gluing using (Gluing; face; on; under; map; _[_]ᴳ)
open import Syntax.Glued
open import Cubes.Base Variables hiding (says)
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables using (moved-terms; same-terms)
open import Valued.Cubes Variables
open import Valued.Operations Variables using (along; along-shift; along-same)
open import Valued.Equivalences Variables decisions
open import Valued.Gluings Variables decisions
open import Valued.GluedValues Variables decisions
open import Valued.GluedType Variables decisions
open import Valued.Terms Variables
open Decisions decisions

unglued : (g : Gluingᵛ (yoᵛ Ψ) i) → Tm (cube Ψ) (Glued ⌊ g ⌋ᴳ) → Tm (cube Ψ) ⌊ type-of (belowᵛ g) ⌋ᵀ
unglued g t = unglue {g = ⌊ g ⌋ᴳ} t refl refl

opaque
  -- Applying the map at a cube that reaches the face
  called : (g : Gluingᵛ (yoᵛ Ψ) i) (t : Tm (cube Ψ) (Glued ⌊ g ⌋ᴳ)) (ρ : Φ ⇒ Ψ) (f : faceᵛ g [ ρ ]I ≡ finish) → Holdsᵛ (type-of (top-at g ρ f)) (on-top g t ρ f) → Tmᵛ (yoᵛ Φ) (type-of (belowᵛ g) [ onᵛ ρ ]ᵛᵀ)
  called g t ρ f v = callᵛ {T = type-of (top-at g ρ f)} {type-of (belowᵛ g) [ onᵛ ρ ]ᵛᵀ} (map-at g ρ f) (tmᵛ (type-of (top-at g ρ f)) (on-top g t ρ f) v)

  called-is : (g : Gluingᵛ (yoᵛ Ψ) i) (t : Tm (cube Ψ) (Glued ⌊ g ⌋ᴳ)) (ρ : Φ ⇒ Ψ) (f : faceᵛ g [ ρ ]I ≡ finish) (v : Holdsᵛ (type-of (top-at g ρ f)) (on-top g t ρ f)) → ⌊ called g t ρ f v ⌋ᵗ ≡ unglued g t [ ρ ] refl
  called-is g t ρ f v = cong (_[ _,F_ {r = faceᵛ g} ρ f ] refl) (unglue-reached ⌊ g ⌋ᴳ t)

  called-moved : (g : Gluingᵛ (yoᵛ Ψ) i) (t : Tm (cube Ψ) (Glued ⌊ g ⌋ᴳ)) (ρ : Φ ⇒ Ψ) (f : faceᵛ g [ ρ ]I ≡ finish) (v : Holdsᵛ (type-of (top-at g ρ f)) (on-top g t ρ f)) (δ : Φ' ⇒ Φ) (f' : faceᵛ g [ ρ ∘ δ ]I ≡ finish) →
    called g t ρ f v [ onᵛ δ ]ᵛ refl ≡ω called g t (ρ ∘ δ) f' (shiftᵛ (type-of (top-at g ρ f)) (on-top g t ρ f) v δ)
  called-moved g t ρ f v δ f' = refl

  -- Applying the map after replacing places is the same as looking at a further cube.
  called-after : (g : Gluingᵛ (yoᵛ Ψ) i) (t : Tm (cube Ψ) (Glued ⌊ g ⌋ᴳ)) (δ : Φ ⇒ Ψ) (ρ : Φ' ⇒ Φ) (f : faceᵛ g [ δ ∘ ρ ]I ≡ finish) (v : Holdsᵛ (type-of (top-at g (δ ∘ ρ) f)) (on-top g t (δ ∘ ρ) f)) →
    called (g [ onᵛ δ ]ᴳᵛ) (t [ δ ] refl) ρ f v ≡ω called g t (δ ∘ ρ) f v
  called-after g t δ ρ f v = refl

  called-fits : (g : Gluingᵛ (yoᵛ Ψ) i) (t : Tm (cube Ψ) (Glued ⌊ g ⌋ᴳ)) (v : Parts g t) (ρ : Φ ⇒ Ψ) (f : faceᵛ g [ ρ ]I ≡ finish) →
    called g t ρ f (Parts.top-value v Φ ρ f) ≡ω tmᵛ (type-of (belowᵛ g)) (unglued g t) (Parts.below-value v) [ onᵛ ρ ]ᵛ refl
  called-fits g t v ρ f = Parts.values-fit v _ ρ f

unglued-value : (g : Gluingᵛ (yoᵛ Ψ) i) (d : Reached? (faceᵛ g)) (t : Tm (cube Ψ) (Glued ⌊ g ⌋ᴳ)) → ValueAt g d t → Holdsᵛ (type-of (belowᵛ g)) (unglued g t)
unglued-value g (is-reached f) t v = along (type-of (belowᵛ g)) (called g t id f v) (called-is g t id f v)
unglued-value g (not-reached n) t v = Parts.below-value v

unglued-shift : (g : Gluingᵛ (yoᵛ Ψ) i) (d : Reached? (faceᵛ g)) (t : Tm (cube Ψ) (Glued ⌊ g ⌋ᴳ)) (v : ValueAt g d t) (δ : Φ ⇒ Ψ) (d' : Reached? (faceᵛ g [ δ ]I)) →
  shiftᵛ (type-of (belowᵛ g)) (unglued g t) (unglued-value g d t v) δ ≡ unglued-value (g [ onᵛ δ ]ᴳᵛ) d' (t [ δ ] refl) (shift-value g d t v δ d')
unglued-shift g (is-reached f) t v δ (is-reached f') = along-shift (type-of (belowᵛ g)) (called g t id f v) (called-is g t id f v) δ
  (transω (called-moved g t id f v δ f') (symω (called-after g t δ id f' _))) (called-is (g [ onᵛ δ ]ᴳᵛ) (t [ δ ] refl) id f' (shift-value g (is-reached f) t v δ (is-reached f')))
unglued-shift g (is-reached f) t v δ (not-reached n) = nothing-equal (n (cong (_[ δ ]I) f))
unglued-shift {Φ = Φ} g (not-reached n) t v δ (is-reached f') = sym (along-same (type-of (belowᵛ g) [ onᵛ δ ]ᵛᵀ) (called (g [ onᵛ δ ]ᴳᵛ) (t [ δ ] refl) id f' (Parts.top-value v Φ δ f'))
  (tmᵛ (type-of (belowᵛ g)) (unglued g t) (Parts.below-value v) [ onᵛ δ ]ᵛ refl) (transω (called-after g t δ id f' _) (called-fits g t v δ f')) (called-is (g [ onᵛ δ ]ᴳᵛ) (t [ δ ] refl) id f' (Parts.top-value v Φ δ f')) refl)
unglued-shift g (not-reached n) t v δ (not-reached n') = refl
