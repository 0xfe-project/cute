import Cubes.Decisions

module Valued.Glue (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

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
open import Valued.Joins Variables using (moved-terms; same-terms)
open import Valued.Cubes Variables
open import Valued.Operations Variables using (along; along-shift; along-same)
open import Valued.Equivalences Variables decisions
open import Valued.Gluings Variables decisions
open import Valued.GluedValues Variables decisions
open import Valued.GluedType Variables decisions
open import Valued.Gluing Variables decisions
open import Valued.Terms Variables
open Decisions decisions

-- An element on the face fits an element of the type below.
Fitsᵛ : (g : Gluingᵛ Γᵛ i) → Tmᵛ (Γᵛ ▷Fᵛ faceᵛ g) (type-of (topᵛ g)) → Tmᵛ Γᵛ (type-of (belowᵛ g)) → Prop
Fitsᵛ g t b = callᵛ {T = type-of (topᵛ g)} {type-of (belowᵛ g) [ pFᵛ {r = faceᵛ g} ]ᵛᵀ} (mapᵛ g) t ≡ω b [ pFᵛ {r = faceᵛ g} ]ᵛ refl

syn-fits : (g : Gluingᵛ Γᵛ i) {t : Tmᵛ (Γᵛ ▷Fᵛ faceᵛ g) (type-of (topᵛ g))} {b : Tmᵛ Γᵛ (type-of (belowᵛ g))} → Fitsᵛ g t b → Fits ⌊ g ⌋ᴳ ⌊ t ⌋ᵗ ⌊ b ⌋ᵗ
syn-fits g {t} {b} h = same-terms h

opaque
  moved-fits : (g : Gluingᵛ Γᵛ i) {t : Tmᵛ (Γᵛ ▷Fᵛ faceᵛ g) (type-of (topᵛ g))} {b : Tmᵛ Γᵛ (type-of (belowᵛ g))} → Fitsᵛ g t b → (σ : Subᵛ Δᵛ Γᵛ) →
    Fitsᵛ (g [ σ ]ᴳᵛ) (t [ _↑Fᵛ {r = faceᵛ g} σ ]ᵛ refl) (b [ σ ]ᵛ refl)
  moved-fits g h σ = moved-terms (_↑Fᵛ {r = faceᵛ g} σ) h

-- The element on the face, at a cube that reaches it
placed : (g : Gluingᵛ (yoᵛ Ψ) i) → Tmᵛ (yoᵛ Ψ ▷Fᵛ faceᵛ g) (type-of (topᵛ g)) → (ρ : Φ ⇒ Ψ) (f : faceᵛ g [ ρ ]I ≡ finish) → Tmᵛ (yoᵛ Φ) (type-of (top-at g ρ f))
placed g t ρ f = t [ _,Fᵛ_ {r = faceᵛ g} (onᵛ ρ) f ]ᵛ refl

module _ (g : Gluingᵛ (yoᵛ Ψ) i) (t : Tmᵛ (yoᵛ Ψ ▷Fᵛ faceᵛ g) (type-of (topᵛ g))) (b : Tmᵛ (yoᵛ Ψ) (type-of (belowᵛ g))) (h : Fitsᵛ g t b) where
  stuck : Tm (cube Ψ) (Glued ⌊ g ⌋ᴳ)
  stuck = glue {g = ⌊ g ⌋ᴳ} ⌊ t ⌋ᵗ ⌊ b ⌋ᵗ (syn-fits g {t} {b} h) refl

  opaque
    placed-is : (ρ : Φ ⇒ Ψ) (f : faceᵛ g [ ρ ]I ≡ finish) → ⌊ placed g t ρ f ⌋ᵗ ≡ on-top g stuck ρ f
    placed-is ρ f = sym (cong (_[ id ] sym (Glued-reached (⌊ g ⌋ᴳ [ ρ ]ᴳ) f))
      (glue-reached (⌊ g ⌋ᴳ [ ρ ]ᴳ) (⌊ t ⌋ᵗ [ _↑F {r = faceᵛ g} ρ ] refl) (⌊ b ⌋ᵗ [ ρ ] refl) (cong (_[ _↑F {r = faceᵛ g} ρ ] refl) (syn-fits g {t} {b} h)) f))

  on-face-value : (ρ : Φ ⇒ Ψ) (f : faceᵛ g [ ρ ]I ≡ finish) → Holdsᵛ (type-of (top-at g ρ f)) (on-top g stuck ρ f)
  on-face-value ρ f = along (type-of (top-at g ρ f)) (placed g t ρ f) (placed-is ρ f)

  on-face-shift : (ρ : Φ ⇒ Ψ) (f : faceᵛ g [ ρ ]I ≡ finish) (δ : Φ' ⇒ Φ) → shiftᵛ (type-of (top-at g ρ f)) (on-top g stuck ρ f) (on-face-value ρ f) δ ≡ on-face-value (ρ ∘ δ) (cong (_[ δ ]I) f)
  on-face-shift ρ f δ = along-shift (type-of (top-at g ρ f)) (placed g t ρ f) (placed-is ρ f) δ refl (placed-is (ρ ∘ δ) (cong (_[ δ ]I) f))

opaque
  unfolding called

  -- Applying the map to the element on the face gives the element below.
  placed-fits : (g : Gluingᵛ (yoᵛ Ψ) i) (t : Tmᵛ (yoᵛ Ψ ▷Fᵛ faceᵛ g) (type-of (topᵛ g))) (b : Tmᵛ (yoᵛ Ψ) (type-of (belowᵛ g))) (h : Fitsᵛ g t b) (ρ : Φ ⇒ Ψ) (f : faceᵛ g [ ρ ]I ≡ finish) →
    called g (stuck g t b h) ρ f (on-face-value g t b h ρ f) ≡ω b [ onᵛ ρ ]ᵛ refl
  placed-fits g t b h ρ f = transω (congω (callᵛ {T = type-of (top-at g ρ f)} {type-of (belowᵛ g) [ onᵛ ρ ]ᵛᵀ} (map-at g ρ f)) (tm-along (type-of (top-at g ρ f)) (placed g t ρ f) (placed-is g t b h ρ f)))
    (moved-terms (_,Fᵛ_ {r = faceᵛ g} (onᵛ ρ) f) h)

module _ (g : Gluingᵛ (yoᵛ Ψ) i) (t : Tmᵛ (yoᵛ Ψ ▷Fᵛ faceᵛ g) (type-of (topᵛ g))) (b : Tmᵛ (yoᵛ Ψ) (type-of (belowᵛ g))) (h : Fitsᵛ g t b) where
  glued-value : (d : Reached? (faceᵛ g)) → ValueAt g d (stuck g t b h)
  glued-value (is-reached f) = on-face-value g t b h id f
  glued-value (not-reached n) = parts (atᵛ (type-of (belowᵛ g)) b) (λ Φ → on-face-value g t b h) (λ Φ ρ f Φ' δ → on-face-shift g t b h ρ f δ)
    λ Φ ρ f → transω (placed-called ρ f) (symω (moved-terms (onᵛ ρ) (tm-at (type-of (belowᵛ g)) b)))
    where
    opaque
      unfolding called
      placed-called : ∀ {Φ} (ρ : Φ ⇒ Ψ) (f : faceᵛ g [ ρ ]I ≡ finish) → callᵛ {T = type-of (top-at g ρ f)} {type-of (belowᵛ g) [ onᵛ ρ ]ᵛᵀ} (map-at g ρ f)
        (tmᵛ (type-of (top-at g ρ f)) (on-top g (stuck g t b h) ρ f) (on-face-value g t b h ρ f)) ≡ω b [ onᵛ ρ ]ᵛ refl
      placed-called ρ f = placed-fits g t b h ρ f

module _ (g : Gluingᵛ (yoᵛ Ψ) i) (t : Tmᵛ (yoᵛ Ψ ▷Fᵛ faceᵛ g) (type-of (topᵛ g))) (b : Tmᵛ (yoᵛ Ψ) (type-of (belowᵛ g))) (h : Fitsᵛ g t b) (δ : Φ ⇒ Ψ) where
  private
    t' : Tmᵛ (yoᵛ Φ ▷Fᵛ faceᵛ g [ δ ]I) (type-of (topᵛ g) [ _↑Fᵛ {r = faceᵛ g} (onᵛ {yoᵛ Φ} δ) ]ᵛᵀ)
    t' = t [ _↑Fᵛ {r = faceᵛ g} (onᵛ {yoᵛ Φ} δ) ]ᵛ refl
    b' : Tmᵛ (yoᵛ Φ) (type-of (belowᵛ g) [ onᵛ δ ]ᵛᵀ)
    b' = b [ onᵛ δ ]ᵛ refl

  on-face-after : (h' : Fitsᵛ (g [ onᵛ δ ]ᴳᵛ) t' b') (ρ : Φ' ⇒ Φ) (f : faceᵛ g [ δ ∘ ρ ]I ≡ finish) → on-face-value g t b h (δ ∘ ρ) f ≡ on-face-value (g [ onᵛ δ ]ᴳᵛ) t' b' h' ρ f
  on-face-after h' ρ f = refl

  glued-shift : (h' : Fitsᵛ (g [ onᵛ δ ]ᴳᵛ) t' b') (d : Reached? (faceᵛ g)) (d' : Reached? (faceᵛ g [ δ ]I)) →
    shift-value g d (stuck g t b h) (glued-value g t b h d) δ d' ≡ glued-value (g [ onᵛ δ ]ᴳᵛ) t' b' h' d'
  glued-shift h' (is-reached f) (is-reached f') = trans (on-face-shift g t b h id f δ) (on-face-after h' id f')
  glued-shift h' (is-reached f) (not-reached n) = nothing-equal (n (cong (_[ δ ]I) f))
  glued-shift h' (not-reached n) (is-reached f') = on-face-after h' id f'
  glued-shift h' (not-reached n) (not-reached n') = parts-equal (g [ onᵛ δ ]ᴳᵛ) {stuck (g [ onᵛ δ ]ᴳᵛ) t' b' h'} (moved-parts g (stuck g t b h) (glued-value g t b h (not-reached n)) δ) (glued-value (g [ onᵛ δ ]ᴳᵛ) t' b' h' (not-reached n')) (at-shift b δ) λ Φ ρ f → on-face-after h' ρ f
