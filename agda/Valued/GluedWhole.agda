import Cubes.Decisions

module Valued.GluedWhole (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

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


open import Valued.GluedLaws Variables decisions

-- An element of a glued type on the face
Glued-onᵛ : (g : Gluingᵛ Γᵛ i) → Gluedᵛ (g [ pFᵛ {r = faceᵛ g} ]ᴳᵛ) ≡ω type-of (topᵛ g)
Glued-onᵛ g = Glued-reachedᵛ (g [ pFᵛ {r = faceᵛ g} ]ᴳᵛ) on-face

on-the-faceᵛ : (g : Gluingᵛ Γᵛ i) → Tmᵛ Γᵛ (Gluedᵛ g) → Tmᵛ (Γᵛ ▷Fᵛ faceᵛ g) (type-of (topᵛ g))
on-the-faceᵛ g t = t [ pFᵛ {r = faceᵛ g} ]ᵛ symω (Glued-onᵛ g)

along-given : (T : Tyᵛ (yoᵛ Ψ) i) (s : Tmᵛ (yoᵛ Ψ) T) {u : Tm (cube Ψ) ⌊ T ⌋ᵀ} (w : Holdsᵛ T u) → s ≡ω tmᵛ T u w → (e : ⌊ s ⌋ᵗ ≡ u) → along T s e ≡ w
along-given T s w refl e = refl

along-carried : ∀ {ℓ} {Z : Set ℓ} (T : Tyᵛ (yoᵛ Ψ) i) (F : Z → Tm (cube Ψ) ⌊ T ⌋ᵀ) (s : Tmᵛ (yoᵛ Ψ) T) {z z' : Z} (e' : ⌊ s ⌋ᵗ ≡ F z) (e : z ≡ z') →
  carry₀ (λ x _ → Holdsᵛ T (F x)) (along T s e') e ≡ along T s (trans e' (cong F e))
along-carried T F s e' refl = refl

carried-along : ∀ {ℓ m n} {X : Set ℓ} {Y : Set m} (f : X → Y) (P : Y → Set n) {x y : X} (v : P (f x)) (e : x ≡ y) → carry₀ (λ z _ → P (f z)) v e ≡ carry₀ (λ z _ → P z) v (cong f e)
carried-along f P v refl = refl

module _ (g : Gluingᵛ (yoᵛ Ψ) i) where
  parts-along : {u u' : Tm (cube Ψ) (Glued ⌊ g ⌋ᴳ)} (e : u ≡ u') (v : Parts g u) (w : Parts g u') →
    carry₀ (λ z _ → Holdsᵛ (type-of (belowᵛ g)) (unglued g z)) (Parts.below-value v) e ≡ Parts.below-value w →
    (∀ Φ (ρ : Φ ⇒ Ψ) (f : faceᵛ g [ ρ ]I ≡ finish) → carry₀ (λ z _ → Holdsᵛ (type-of (top-at g ρ f)) (on-top g z ρ f)) (Parts.top-value v Φ ρ f) e ≡ Parts.top-value w Φ ρ f) →
    carry₀ (λ z _ → Parts g z) v e ≡ w
  parts-along refl v w a b = parts-equal g v w a b

  -- What is glued from the parts of a value is that value.
  value-whole : (t : Tmᵛ (yoᵛ Ψ ▷Fᵛ faceᵛ g) (type-of (topᵛ g))) (b : Tmᵛ (yoᵛ Ψ) (type-of (belowᵛ g))) (h : Fitsᵛ g t b) (d : Reached? (faceᵛ g)) {u : Tm (cube Ψ) (Glued ⌊ g ⌋ᴳ)} (v : ValueAt g d u) (e : stuck g t b h ≡ u) →
    b ≡ω tmᵛ (type-of (belowᵛ g)) (unglued g u) (unglued-value g d u v) →
    (∀ Φ (ρ : Φ ⇒ Ψ) (f : faceᵛ g [ ρ ]I ≡ finish) → placed g t ρ f ≡ω tmᵛ (type-of (top-at g ρ f)) (on-top g u ρ f) (shift-value g d u v ρ (is-reached f))) →
    carry₀ (λ z _ → ValueAt g d z) (glued-value g t b h d) e ≡ v
  value-whole t b h (is-reached f) {u} v e B K = trans (along-carried (type-of (top-at g id f)) (λ z → on-top g z id f) (placed g t id f) (placed-is g t b h id f) e)
    (along-given (type-of (top-at g id f)) (placed g t id f) v (transω (K Ψ id f) (same-value-terms (type-of (top-at g id f)) (on-top g u id f) (shift-idᵛ (type-of (top-at g id f)) (on-top g u id f) v))) _)
  value-whole t b h (not-reached n) {u} v e B K = parts-along e (glued-value g t b h (not-reached n)) v
    (trans (carried-along (unglued g) (Holdsᵛ (type-of (belowᵛ g))) (atᵛ (type-of (belowᵛ g)) b) e) (along-given (type-of (belowᵛ g)) b (Parts.below-value v) B (cong (unglued g) e)))
    λ Φ ρ f → trans (along-carried (type-of (top-at g ρ f)) (λ z → on-top g z ρ f) (placed g t ρ f) (placed-is g t b h ρ f) e) (along-given (type-of (top-at g ρ f)) (placed g t ρ f) (Parts.top-value v Φ ρ f) (K Φ ρ f) _)

-- The value on the face, however it is found out that the face is reached
value-on-face : (g : Gluingᵛ (yoᵛ Ψ) i) (d : Reached? (faceᵛ g)) (u : Tm (cube Ψ) (Glued ⌊ g ⌋ᴳ)) (v : ValueAt g d u) (ρ : Φ ⇒ Ψ) (f : faceᵛ g [ ρ ]I ≡ finish) (d' : Reached? (faceᵛ g [ ρ ]I)) →
  carry₀ (λ X _ → X) (shift-value g d u v ρ d') (reached-value (g [ onᵛ ρ ]ᴳᵛ) f d' (u [ ρ ] refl)) ≡ shift-value g d u v ρ (is-reached f)
value-on-face g d u v ρ f (is-reached f') = refl
value-on-face g d u v ρ f (not-reached n) = nothing-equal (n f)

element-on-face : (g : Gluingᵛ (yoᵛ Ψ) i) (t : Tmᵛ (yoᵛ Ψ) (Gluedᵛ g)) (ρ : Φ ⇒ Ψ) (f : faceᵛ g [ ρ ]I ≡ finish) →
  t [ onᵛ ρ ]ᵛ symω (Glued-reachedᵛ (g [ onᵛ ρ ]ᴳᵛ) f) ≡ω tmᵛ (type-of (top-at g ρ f)) (on-top g ⌊ t ⌋ᵗ ρ f) (shift-value g (decide Ψ (faceᵛ g)) ⌊ t ⌋ᵗ (value-of g t) ρ (is-reached f))
element-on-face {Ψ = Ψ} {Φ = Φ} g t ρ f = transω (congω (λ (u : Tmᵛ (yoᵛ Φ) (Gluedᵛ (g [ onᵛ ρ ]ᴳᵛ))) → u [ idᵛ ]ᵛ symω (Glued-reachedᵛ (g [ onᵛ ρ ]ᴳᵛ) f)) (symω (element-value (g [ onᵛ ρ ]ᴳᵛ) (t [ onᵛ ρ ]ᵛ refl))))
  (transω (element-reached (g [ onᵛ ρ ]ᴳᵛ) f (⌊ t ⌋ᵗ [ ρ ] refl) (value-of (g [ onᵛ ρ ]ᴳᵛ) (t [ onᵛ ρ ]ᵛ refl)))
  (same-value-terms (type-of (top-at g ρ f)) (on-top g ⌊ t ⌋ᵗ ρ f)
    (trans (cong (λ v → carry₀ (λ X _ → X) v (reached-value (g [ onᵛ ρ ]ᴳᵛ) f (decide Φ (faceᵛ g [ ρ ]I)) (⌊ t ⌋ᵗ [ ρ ] refl))) (sym (value-moved g t ρ)))
      (value-on-face g (decide Ψ (faceᵛ g)) ⌊ t ⌋ᵗ (value-of g t) ρ f (decide Φ (faceᵛ g [ ρ ]I))))))

same-element : (g : Gluingᵛ (yoᵛ Ψ) i) {u u' : Tm (cube Ψ) (Glued ⌊ g ⌋ᴳ)} (e : u ≡ u') (v : ValueAt g (decide Ψ (faceᵛ g)) u) (v' : ValueAt g (decide Ψ (faceᵛ g)) u') →
  carry₀ (λ z _ → ValueAt g (decide Ψ (faceᵛ g)) z) v e ≡ v' → element g u v ≡ω element g u' v'
same-element g refl v v' refl = refl

cube-glue-below : (g : Gluingᵛ (yoᵛ Ψ) i) (t : Tmᵛ (yoᵛ Ψ) (Gluedᵛ g)) (h : Fitsᵛ g (on-the-faceᵛ g t) (bare-below g t)) → bare-glue g (on-the-faceᵛ g t) (bare-below g t) h ≡ω t
cube-glue-below {Ψ = Ψ} g t h = transω (glue-at g (on-the-faceᵛ g t) (bare-below g t) h) (transω
  (same-element g (glue-unglue ⌊ g ⌋ᴳ ⌊ t ⌋ᵗ) (glued-value g (on-the-faceᵛ g t) (bare-below g t) h (decide Ψ (faceᵛ g))) (value-of g t)
    (value-whole g (on-the-faceᵛ g t) (bare-below g t) h (decide Ψ (faceᵛ g)) (value-of g t) (glue-unglue ⌊ g ⌋ᴳ ⌊ t ⌋ᵗ) (below-at g t) λ Φ ρ f → element-on-face g t ρ f))
  (element-value g t))

-- The same laws in every context
module _ (g : Gluingᵛ Γᵛ i) where
  unglue-glueᵛ : (t : Tmᵛ (Γᵛ ▷Fᵛ faceᵛ g) (type-of (topᵛ g))) (b : Tmᵛ Γᵛ (type-of (belowᵛ g))) (h : Fitsᵛ g t b) {D : Tyᵛ Γᵛ i} (d : D ≡ω type-of (belowᵛ g)) →
    unglueᵛ g (glueᵛ g t b h refl) d ≡ω b [ idᵛ ]ᵛ d
  unglue-glueᵛ t b h refl = equal-over-cubes _ _ refl λ Ψ σ → transω (unglue-is (g [ σ ]ᴳᵛ) (glueᵛ g t b h refl [ σ ]ᵛ refl)) (transω
    (congω (bare-below (g [ σ ]ᴳᵛ)) (glue-is (g [ σ ]ᴳᵛ) (t [ _↑Fᵛ {r = faceᵛ g} σ ]ᵛ refl) (b [ σ ]ᵛ refl) (moved-fits g {t} {b} h σ)))
    (cube-below-glue (g [ σ ]ᴳᵛ) (t [ _↑Fᵛ {r = faceᵛ g} σ ]ᵛ refl) (b [ σ ]ᵛ refl) (moved-fits g {t} {b} h σ)))

  unglue-reachedᵛ : (t : Tmᵛ Γᵛ (Gluedᵛ g)) → Fitsᵛ g (on-the-faceᵛ g t) (unglueᵛ g t refl)
  unglue-reachedᵛ t = equal-over-cubes _ _ (unglue-reached ⌊ g ⌋ᴳ ⌊ t ⌋ᵗ) λ Ψ σ →
    transω (cube-below-reached (g [ pFᵛ {r = faceᵛ g} ∘ᵛ σ ]ᴳᵛ) (t [ pFᵛ {r = faceᵛ g} ∘ᵛ σ ]ᵛ refl) (cong (_[ ⌊ σ ⌋ˢ ]I) (on-face {r = faceᵛ g}))) (symω (unglue-is (g [ pFᵛ {r = faceᵛ g} ∘ᵛ σ ]ᴳᵛ) (t [ pFᵛ {r = faceᵛ g} ∘ᵛ σ ]ᵛ refl)))

  glue-unglueᵛ : (t : Tmᵛ Γᵛ (Gluedᵛ g)) → glueᵛ g (on-the-faceᵛ g t) (unglueᵛ g t refl) (unglue-reachedᵛ t) refl ≡ω t
  glue-unglueᵛ t = equal-over-cubes _ _ (glue-unglue ⌊ g ⌋ᴳ ⌊ t ⌋ᵗ) λ Ψ σ → transω (glue-is (g [ σ ]ᴳᵛ) (on-the-faceᵛ (g [ σ ]ᴳᵛ) (t [ σ ]ᵛ refl)) (unglueᵛ (g [ σ ]ᴳᵛ) (t [ σ ]ᵛ refl) refl) _)
    (whole Ψ σ (unglue-is (g [ σ ]ᴳᵛ) (t [ σ ]ᵛ refl)) _)
    where
    whole : ∀ Ψ (σ : Subᵛ (yoᵛ Ψ) _) {b : Tmᵛ (yoᵛ Ψ) (type-of (belowᵛ g) [ σ ]ᵛᵀ)} → b ≡ω bare-below (g [ σ ]ᴳᵛ) (t [ σ ]ᵛ refl) → (h : Fitsᵛ (g [ σ ]ᴳᵛ) (on-the-faceᵛ (g [ σ ]ᴳᵛ) (t [ σ ]ᵛ refl)) b) →
      bare-glue (g [ σ ]ᴳᵛ) (on-the-faceᵛ (g [ σ ]ᴳᵛ) (t [ σ ]ᵛ refl)) b h ≡ω t [ σ ]ᵛ refl
    whole Ψ σ refl h = cube-glue-below (g [ σ ]ᴳᵛ) (t [ σ ]ᵛ refl) h

  glue-reachedᵛ : (t : Tmᵛ (Γᵛ ▷Fᵛ faceᵛ g) (type-of (topᵛ g))) (b : Tmᵛ Γᵛ (type-of (belowᵛ g))) (h : Fitsᵛ g t b) (f : faceᵛ g ≡ finish) →
    glueᵛ g t b h (symω (Glued-reachedᵛ g f)) ≡ω t [ _,Fᵛ_ {r = faceᵛ g} idᵛ f ]ᵛ refl
  glue-reachedᵛ t b h f = equal-over-cubes _ _ (cong (_[ id ] sym (Glued-reached ⌊ g ⌋ᴳ f)) (glue-reached ⌊ g ⌋ᴳ ⌊ t ⌋ᵗ ⌊ b ⌋ᵗ (syn-fits g {t} {b} h) f)) λ Ψ σ →
    transω (congω (λ (u : Tmᵛ (yoᵛ Ψ) (Gluedᵛ (g [ σ ]ᴳᵛ))) → u [ idᵛ ]ᵛ symω (Glued-reachedᵛ (g [ σ ]ᴳᵛ) (cong (_[ ⌊ σ ⌋ˢ ]I) f))) (glue-is (g [ σ ]ᴳᵛ) (t [ _↑Fᵛ {r = faceᵛ g} σ ]ᵛ refl) (b [ σ ]ᵛ refl) (moved-fits g {t} {b} h σ)))
      (cube-glue-reached (g [ σ ]ᴳᵛ) (t [ _↑Fᵛ {r = faceᵛ g} σ ]ᵛ refl) (b [ σ ]ᵛ refl) (moved-fits g {t} {b} h σ) (cong (_[ ⌊ σ ⌋ˢ ]I) f))
