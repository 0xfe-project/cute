open import Cubes.Decisions

module Valued.GluedValues (decisions : Decisions) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Terms.Gluing using (Gluing; face; on; under; map; _[_]ᴳ)
open import Syntax.Glued
open import Cubes.Base
open import Cubes.Kan using (About; about)
open import Cubes.Contexts
open Contexts contexts
open import Cubes.KanArrows using (yo; yo-self)
open import Valued.Contexts
open import Valued.Faces
open import Valued.Moves
open import Valued.Cubes
open import Valued.Described
open import Valued.Equivalences decisions
open import Valued.Gluings decisions

nothing-from : ∀ {ℓ} {A : Set ℓ} → ⊥ᵖ → A
nothing-from ()

nothing-equal : ∀ {ℓ} {A : Set ℓ} {x y : A} → ⊥ᵖ → x ≡ y
nothing-equal ()

-- Functions on proofs are equal if their values are.
data Proof (P : Prop) : Set where
  proof : P → Proof P

on-proofs : ∀ {ℓ} {P : Prop} {B : P → Set ℓ} {x y : ∀ p → B p} → (∀ p → x p ≡ y p) → x ≡ y
on-proofs {P = P} {B} {x} {y} e = cong (λ h p → h (proof p)) {applied x} {applied y} (pointwise λ { (proof p) → e p })
  where
  known : Proof P → P
  known (proof p) = p
  applied : (∀ p → B p) → (b : Proof P) → B (known b)
  applied x (proof p) = x p

module _ {Ψ : Cube} (g : Gluingᵛ (yoᵛ Ψ) i) where
  -- The type given on the face, over a cube that reaches the face
  top-at : (ρ : Φ ⇒ Ψ) → faceᵛ g [ ρ ]I ≡ finish → Kan (yoᵛ Φ) i
  top-at ρ f = topᵛ g [ _,Fᵛ_ {r = faceᵛ g} (onᵛ ρ) f ]ᴷᵛ

  map-at : (ρ : Φ ⇒ Ψ) (f : faceᵛ g [ ρ ]I ≡ finish) → Tmᵛ (yoᵛ Φ) (Arrowᵛ (type-of (top-at ρ f)) (type-of (belowᵛ g) [ onᵛ ρ ]ᵛᵀ))
  map-at ρ f = mapᵛ g [ _,Fᵛ_ {r = faceᵛ g} (onᵛ ρ) f ]ᵛ refl

  -- An element of the glued type, as an element of the type that is given on the face
  on-top : Tm (cube Ψ) (Glued ⌊ g ⌋ᴳ) → (ρ : Φ ⇒ Ψ) (f : faceᵛ g [ ρ ]I ≡ finish) → Tm (cube Φ) ⌊ type-of (top-at ρ f) ⌋ᵀ
  on-top t ρ f = t [ ρ ] sym (Glued-reached (⌊ g ⌋ᴳ [ ρ ]ᴳ) f)

  -- Outside the face, an element has a value in the type below, and one in the type on the face wherever it is reached.
  record Parts (t : Tm (cube Ψ) (Glued ⌊ g ⌋ᴳ)) : Set (lev i) where
    constructor parts
    field
      below-value : Holdsᵛ (type-of (belowᵛ g)) (unglue {g = ⌊ g ⌋ᴳ} t refl refl)
      top-value : ∀ Φ (ρ : Φ ⇒ Ψ) (f : faceᵛ g [ ρ ]I ≡ finish) → Holdsᵛ (type-of (top-at ρ f)) (on-top t ρ f)
      top-shift : ∀ Φ (ρ : Φ ⇒ Ψ) (f : faceᵛ g [ ρ ]I ≡ finish) Φ' (δ : Φ' ⇒ Φ) → shiftᵛ (type-of (top-at ρ f)) (on-top t ρ f) (top-value Φ ρ f) δ ≡ top-value Φ' (ρ ∘ δ) (cong (_[ δ ]I) f)
      values-fit : ∀ Φ (ρ : Φ ⇒ Ψ) (f : faceᵛ g [ ρ ]I ≡ finish) →
        callᵛ {T = type-of (top-at ρ f)} {type-of (belowᵛ g) [ onᵛ ρ ]ᵛᵀ} (map-at ρ f) (tmᵛ (type-of (top-at ρ f)) (on-top t ρ f) (top-value Φ ρ f)) ≡ω tmᵛ (type-of (belowᵛ g)) (unglue {g = ⌊ g ⌋ᴳ} t refl refl) below-value [ onᵛ ρ ]ᵛ refl

  parts-equal : {t : Tm (cube Ψ) (Glued ⌊ g ⌋ᴳ)} (v w : Parts t) → Parts.below-value v ≡ Parts.below-value w → (∀ Φ (ρ : Φ ⇒ Ψ) (f : faceᵛ g [ ρ ]I ≡ finish) → Parts.top-value v Φ ρ f ≡ Parts.top-value w Φ ρ f) → v ≡ w
  parts-equal {t} v w a b = build a (pointwise λ Φ → pointwise λ ρ → on-proofs λ f → b Φ ρ f)
    where
    build : ∀ {x x' y y'} → x ≡ x' → y ≡ y' → ∀ {c c' d d'} → parts {t} x y c d ≡ parts x' y' c' d'
    build refl refl = refl
