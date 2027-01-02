import Cubes.Decisions

module Valued.GluedTerms (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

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
open import Valued.Described Variables
open import Valued.Equivalences Variables decisions
open import Valued.Gluings Variables decisions
open import Valued.GluedValues Variables decisions
open import Valued.GluedType Variables decisions
open import Valued.Gluing Variables decisions
open import Valued.Glue Variables decisions
open import Valued.Terms Variables
open Decisions decisions

module _ (g : Gluingᵛ Γᵛ i) (t : Tmᵛ Γᵛ (Gluedᵛ g)) where
  opaque
    unfolding Gluedᵛ

    below-values : Values (type-of (belowᵛ g)) (unglue {g = ⌊ g ⌋ᴳ} ⌊ t ⌋ᵗ refl refl)
    below-values Ψ σ = unglued-value (g [ σ ]ᴳᵛ) (decide Ψ (faceᵛ g [ ⌊ σ ⌋ˢ ]I)) (⌊ t ⌋ᵗ [ ⌊ σ ⌋ˢ ] refl) (atᵛ (Gluedᵛ g [ σ ]ᵛᵀ) (t [ σ ]ᵛ refl))

    below-values-shift : Values-shift (type-of (belowᵛ g)) (unglue {g = ⌊ g ⌋ᴳ} ⌊ t ⌋ᵗ refl refl) below-values
    below-values-shift Ψ σ Φ δ = trans (unglued-shift (g [ σ ]ᴳᵛ) (decide Ψ (faceᵛ g [ ⌊ σ ⌋ˢ ]I)) (⌊ t ⌋ᵗ [ ⌊ σ ⌋ˢ ] refl) (atᵛ (Gluedᵛ g [ σ ]ᵛᵀ) (t [ σ ]ᵛ refl)) δ (decide Φ (faceᵛ g [ ⌊ σ ⌋ˢ ∘ δ ]I)))
      (cong (unglued-value (g [ σ ∘ᵛ onᵛ δ ]ᴳᵛ) (decide Φ (faceᵛ g [ ⌊ σ ⌋ˢ ∘ δ ]I)) (⌊ t ⌋ᵗ [ ⌊ σ ⌋ˢ ∘ δ ] refl)) (at-shift (t [ σ ]ᵛ refl) δ))

opaque
  unfolding below-values

  below-values-moved : (g : Gluingᵛ Γᵛ i) (t : Tmᵛ Γᵛ (Gluedᵛ g)) (σ : Subᵛ Δᵛ Γᵛ) → ∀ Ψ (δ : Subᵛ (yoᵛ Ψ) Δᵛ) → below-values g t Ψ (σ ∘ᵛ δ) ≡ below-values (g [ σ ]ᴳᵛ) (t [ σ ]ᵛ refl) Ψ δ
  below-values-moved g t σ Ψ δ = refl

-- The same term, in a type that is equal to its own
in-type : {A D : Tyᵛ Γᵛ i} {Y : Tyᵛ Δᵛ i} (t : Tmᵛ Γᵛ A) (σ : Subᵛ Δᵛ Γᵛ) (u : Tmᵛ Δᵛ (A [ σ ]ᵛᵀ)) → t [ σ ]ᵛ refl ≡ω u → (d : D ≡ω A) (e : Y ≡ω D [ σ ]ᵛᵀ) → t [ idᵛ ]ᵛ d [ σ ]ᵛ e ≡ω u [ idᵛ ]ᵛ type-at σ e d
in-type t σ u refl refl refl = refl

opaque
  bare-below : (g : Gluingᵛ Γᵛ i) → Tmᵛ Γᵛ (Gluedᵛ g) → Tmᵛ Γᵛ (type-of (belowᵛ g))
  bare-below g t = valued (type-of (belowᵛ g)) (unglue {g = ⌊ g ⌋ᴳ} ⌊ t ⌋ᵗ refl refl) (below-values g t) (below-values-shift g t)

  bare-below-is : (g : Gluingᵛ Γᵛ i) (t : Tmᵛ Γᵛ (Gluedᵛ g)) → bare-below g t ≡ω valued (type-of (belowᵛ g)) (unglue {g = ⌊ g ⌋ᴳ} ⌊ t ⌋ᵗ refl refl) (below-values g t) (below-values-shift g t)
  bare-below-is g t = refl

  syn-bare-below : {g : Gluingᵛ Γᵛ i} {t : Tmᵛ Γᵛ (Gluedᵛ g)} → ⌊ bare-below g t ⌋ᵗ ≡ unglue {g = ⌊ g ⌋ᴳ} ⌊ t ⌋ᵗ refl refl
  syn-bare-below = refl

  bare-below-moved : (g : Gluingᵛ Γᵛ i) (t : Tmᵛ Γᵛ (Gluedᵛ g)) (σ : Subᵛ Δᵛ Γᵛ) → bare-below g t [ σ ]ᵛ refl ≡ω bare-below (g [ σ ]ᴳᵛ) (t [ σ ]ᵛ refl)
  bare-below-moved g t σ = valued-moved (type-of (belowᵛ g)) (unglue {g = ⌊ g ⌋ᴳ} ⌊ t ⌋ᵗ refl refl) (below-values g t) (below-values-shift g t) σ
    (below-values (g [ σ ]ᴳᵛ) (t [ σ ]ᵛ refl)) (below-values-shift (g [ σ ]ᴳᵛ) (t [ σ ]ᵛ refl)) (below-values-moved g t σ)
{-# REWRITE syn-bare-below #-}

opaque
  unglueᵛ : (g : Gluingᵛ Γᵛ i) {D : Tyᵛ Γᵛ i} → Tmᵛ Γᵛ (Gluedᵛ g) → D ≡ω type-of (belowᵛ g) → Tmᵛ Γᵛ D
  unglueᵛ g t d = bare-below g t [ idᵛ ]ᵛ d

  unglue-is : (g : Gluingᵛ Γᵛ i) (t : Tmᵛ Γᵛ (Gluedᵛ g)) → unglueᵛ g t refl ≡ω bare-below g t
  unglue-is g t = refl

  syn-unglue : {g : Gluingᵛ Γᵛ i} {D : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ (Gluedᵛ g)} {d : D ≡ω type-of (belowᵛ g)} → ⌊ unglueᵛ g t d ⌋ᵗ ≡ unglue {g = ⌊ g ⌋ᴳ} ⌊ t ⌋ᵗ refl (same-types d)
  syn-unglue = refl

  unglue[]ᵛ : {g : Gluingᵛ Γᵛ i} {D : Tyᵛ Γᵛ i} {t : Tmᵛ Γᵛ (Gluedᵛ g)} {d : D ≡ω type-of (belowᵛ g)} {σ : Subᵛ Δᵛ Γᵛ} {X : Tyᵛ Δᵛ i} {e : X ≡ω D [ σ ]ᵛᵀ} →
    unglueᵛ g t d [ σ ]ᵛ e ≡ω unglueᵛ (g [ σ ]ᴳᵛ) (t [ σ ]ᵛ refl) (type-at σ e d)
  unglue[]ᵛ {g = g} {t = t} {d} {σ} {e = e} = in-type (bare-below g t) σ (bare-below (g [ σ ]ᴳᵛ) (t [ σ ]ᵛ refl)) (bare-below-moved g t σ) d e
{-# REWRITE syn-unglue unglue[]ᵛ #-}

module _ (g : Gluingᵛ Γᵛ i) (t : Tmᵛ (Γᵛ ▷Fᵛ faceᵛ g) (type-of (topᵛ g))) (b : Tmᵛ Γᵛ (type-of (belowᵛ g))) (h : Fitsᵛ g t b) where
  opaque
    unfolding Gluedᵛ

    glued-values : Values (Gluedᵛ g) (glue {g = ⌊ g ⌋ᴳ} ⌊ t ⌋ᵗ ⌊ b ⌋ᵗ (syn-fits g {t} {b} h) refl)
    glued-values Ψ σ = glued-value (g [ σ ]ᴳᵛ) (t [ _↑Fᵛ {r = faceᵛ g} σ ]ᵛ refl) (b [ σ ]ᵛ refl) (moved-fits g {t} {b} h σ) (decide Ψ (faceᵛ g [ ⌊ σ ⌋ˢ ]I))

    glued-values-shift : Values-shift (Gluedᵛ g) (glue {g = ⌊ g ⌋ᴳ} ⌊ t ⌋ᵗ ⌊ b ⌋ᵗ (syn-fits g {t} {b} h) refl) glued-values
    glued-values-shift Ψ σ Φ δ = glued-shift (g [ σ ]ᴳᵛ) (t [ _↑Fᵛ {r = faceᵛ g} σ ]ᵛ refl) (b [ σ ]ᵛ refl) (moved-fits g {t} {b} h σ) δ (moved-fits g {t} {b} h (σ ∘ᵛ onᵛ δ))
      (decide Ψ (faceᵛ g [ ⌊ σ ⌋ˢ ]I)) (decide Φ (faceᵛ g [ ⌊ σ ⌋ˢ ∘ δ ]I))

opaque
  unfolding glued-values

  glued-values-moved : (g : Gluingᵛ Γᵛ i) (t : Tmᵛ (Γᵛ ▷Fᵛ faceᵛ g) (type-of (topᵛ g))) (b : Tmᵛ Γᵛ (type-of (belowᵛ g))) (h : Fitsᵛ g t b) (σ : Subᵛ Δᵛ Γᵛ) → ∀ Ψ (δ : Subᵛ (yoᵛ Ψ) Δᵛ) →
    glued-values g t b h Ψ (σ ∘ᵛ δ) ≡ glued-values (g [ σ ]ᴳᵛ) (t [ _↑Fᵛ {r = faceᵛ g} σ ]ᵛ refl) (b [ σ ]ᵛ refl) (moved-fits g {t} {b} h σ) Ψ δ
  glued-values-moved g t b h σ Ψ δ = refl

module _ (g : Gluingᵛ Γᵛ i) (t : Tmᵛ (Γᵛ ▷Fᵛ faceᵛ g) (type-of (topᵛ g))) (b : Tmᵛ Γᵛ (type-of (belowᵛ g))) (h : Fitsᵛ g t b) where
  opaque
    bare-glue : Tmᵛ Γᵛ (Gluedᵛ g)
    bare-glue = valued (Gluedᵛ g) (glue {g = ⌊ g ⌋ᴳ} ⌊ t ⌋ᵗ ⌊ b ⌋ᵗ (syn-fits g {t} {b} h) refl) (glued-values g t b h) (glued-values-shift g t b h)

    bare-glue-is : bare-glue ≡ω valued (Gluedᵛ g) (glue {g = ⌊ g ⌋ᴳ} ⌊ t ⌋ᵗ ⌊ b ⌋ᵗ (syn-fits g {t} {b} h) refl) (glued-values g t b h) (glued-values-shift g t b h)
    bare-glue-is = refl

    syn-bare-glue : ⌊ bare-glue ⌋ᵗ ≡ glue {g = ⌊ g ⌋ᴳ} ⌊ t ⌋ᵗ ⌊ b ⌋ᵗ (syn-fits g {t} {b} h) refl
    syn-bare-glue = refl
{-# REWRITE syn-bare-glue #-}

opaque
  unfolding bare-glue

  bare-glue-moved : (g : Gluingᵛ Γᵛ i) (t : Tmᵛ (Γᵛ ▷Fᵛ faceᵛ g) (type-of (topᵛ g))) (b : Tmᵛ Γᵛ (type-of (belowᵛ g))) (h : Fitsᵛ g t b) (σ : Subᵛ Δᵛ Γᵛ) →
    bare-glue g t b h [ σ ]ᵛ refl ≡ω bare-glue (g [ σ ]ᴳᵛ) (t [ _↑Fᵛ {r = faceᵛ g} σ ]ᵛ refl) (b [ σ ]ᵛ refl) (moved-fits g {t} {b} h σ)
  bare-glue-moved g t b h σ = valued-moved (Gluedᵛ g) (glue {g = ⌊ g ⌋ᴳ} ⌊ t ⌋ᵗ ⌊ b ⌋ᵗ (syn-fits g {t} {b} h) refl) (glued-values g t b h) (glued-values-shift g t b h) σ
    (glued-values (g [ σ ]ᴳᵛ) (t [ _↑Fᵛ {r = faceᵛ g} σ ]ᵛ refl) (b [ σ ]ᵛ refl) (moved-fits g {t} {b} h σ))
    (glued-values-shift (g [ σ ]ᴳᵛ) (t [ _↑Fᵛ {r = faceᵛ g} σ ]ᵛ refl) (b [ σ ]ᵛ refl) (moved-fits g {t} {b} h σ)) (glued-values-moved g t b h σ)

opaque
  glueᵛ : (g : Gluingᵛ Γᵛ i) (t : Tmᵛ (Γᵛ ▷Fᵛ faceᵛ g) (type-of (topᵛ g))) (b : Tmᵛ Γᵛ (type-of (belowᵛ g))) → Fitsᵛ g t b → {X : Tyᵛ Γᵛ i} → X ≡ω Gluedᵛ g → Tmᵛ Γᵛ X
  glueᵛ g t b h e = bare-glue g t b h [ idᵛ ]ᵛ e

  glue-is : (g : Gluingᵛ Γᵛ i) (t : Tmᵛ (Γᵛ ▷Fᵛ faceᵛ g) (type-of (topᵛ g))) (b : Tmᵛ Γᵛ (type-of (belowᵛ g))) (h : Fitsᵛ g t b) → glueᵛ g t b h refl ≡ω bare-glue g t b h
  glue-is g t b h = refl

  syn-glue : {g : Gluingᵛ Γᵛ i} {t : Tmᵛ (Γᵛ ▷Fᵛ faceᵛ g) (type-of (topᵛ g))} {b : Tmᵛ Γᵛ (type-of (belowᵛ g))} {h : Fitsᵛ g t b} {X : Tyᵛ Γᵛ i} {e : X ≡ω Gluedᵛ g} →
    ⌊ glueᵛ g t b h e ⌋ᵗ ≡ glue {g = ⌊ g ⌋ᴳ} ⌊ t ⌋ᵗ ⌊ b ⌋ᵗ (syn-fits g {t} {b} h) (same-types e)
  syn-glue = refl

  glue[]ᵛ : {g : Gluingᵛ Γᵛ i} {t : Tmᵛ (Γᵛ ▷Fᵛ faceᵛ g) (type-of (topᵛ g))} {b : Tmᵛ Γᵛ (type-of (belowᵛ g))} {h : Fitsᵛ g t b} {X : Tyᵛ Γᵛ i} {e : X ≡ω Gluedᵛ g}
    {σ : Subᵛ Δᵛ Γᵛ} {Y : Tyᵛ Δᵛ i} {e' : Y ≡ω X [ σ ]ᵛᵀ} →
    glueᵛ g t b h e [ σ ]ᵛ e' ≡ω glueᵛ (g [ σ ]ᴳᵛ) (t [ _↑Fᵛ {r = faceᵛ g} σ ]ᵛ refl) (b [ σ ]ᵛ refl) (moved-fits g {t} {b} h σ) (type-at σ e' e)
  glue[]ᵛ {g = g} {t} {b} {h} {e = e} {σ} {e' = e'} =
    in-type (bare-glue g t b h) σ (bare-glue (g [ σ ]ᴳᵛ) (t [ _↑Fᵛ {r = faceᵛ g} σ ]ᵛ refl) (b [ σ ]ᵛ refl) (moved-fits g {t} {b} h σ)) (bare-glue-moved g t b h σ) e e'
{-# REWRITE syn-glue glue[]ᵛ #-}
