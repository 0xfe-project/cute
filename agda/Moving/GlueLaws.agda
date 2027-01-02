import Cubes.Decisions

module Moving.GlueLaws (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Agda.Primitive using (Propω)
open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Terms.Equivalences
open import Terms.Carrying
open import Terms.Gluing
open import Syntax.Kan
open import Model.Sorts using (fstω)
open import Cubes.KanTypes Variables using (raw)
import Cubes.Splits
import Cubes.Contexts
open import Moving.Base Variables
open import Moving.Whole Variables
open import Moving.Faces Variables decisions
open import Moving.Numbers Variables decisions using (numbers)
open import Moving.Functions Variables decisions
open import Moving.Pairs Variables decisions
open import Moving.Paths Variables decisions
open import Moving.Universes Variables decisions
open import Moving.Transport Variables decisions
open import Moving.NumberCompositions Variables decisions using (compositions)
open import Moving.Equivalences Variables decisions
open import Moving.Maps Variables decisions
open import Moving.Carried Variables decisions
open import Valued.Contexts Variables
open import Valued.GivenSource Variables decisions
open import Valued.Faces Variables
open import Valued.Moves Variables using (Kan; Whole-kan; type-of; _[_]ᴷᵛ; transpᵛ)
open import Valued.Equivalences Variables decisions
open import Valued.Gluings Variables decisions
open import Valued.Carrying Variables decisions
open import Model.Places sorts substitutions contexts
open Places places
open import Model.Faces sorts substitutions contexts places
open Faces faces
open import Model.Transport sorts substitutions contexts places faces
open Transport transport
import Model.Functions
open Model.Functions sorts substitutions contexts
open Functions functions
open import Model.Compositions sorts substitutions contexts places faces numbers
open import Model.Equivalences sorts substitutions contexts functions pairs paths
open import Model.Gluings sorts substitutions contexts places faces functions pairs paths numbers transport compositions universes
open import Moving.Gluings Variables decisions
open import Moving.GluingMoves Variables decisions
open import Moving.Placed Variables
open import Moving.Said Variables
open import Syntax.Glued
open import Valued.GluedType Variables decisions
open import Valued.GluedKinds Variables decisions
open import Valued.Glue Variables decisions
open import Valued.GlueOperations Variables decisions
open import Valued.GluedWhole Variables decisions
open import Model.Sorts using (Σω; _,_)
open import Moving.GluedTypes Variables decisions
open import Valued.Gluing Variables decisions
open import Valued.GluedTerms Variables decisions using (glueᵛ)
open import Moving.GlueOperations Variables decisions

module _ {Γ : Con} {i : Nat} {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) {X : Ty Γ i} {Xᴷ : Tyᴹ Γᴹ i X} {t : Tm (Γ ▷F face g) (on g)} {b : Tm Γ (under g)} (tᴹ : Tmᴹ (Γᴹ ▷Fᴹ faceᴹ gᴹ) (onᴹ gᴹ) t) (bᴹ : Tmᴹ Γᴹ (underᴹ gᴹ) b) (h : Fitsᴹ gᴹ {t} {b} tᴹ bᴹ) (e : Xᴷ is Glued-with gᴹ) where
  opaque
    glue-with : Tmᴹ Γᴹ Xᴷ (glue {g = g} t b (fstω h) (fstω e))
    glue-with = tm-at Xᴷ (glue-of gᴹ (as-top gᴹ tᴹ) (both _ bᴹ) (fits-are gᴹ tᴹ bᴹ h) (transω (ty-is e) (Glued-says gᴹ))) (glue-of-syn gᴹ tᴹ bᴹ (fits-are gᴹ tᴹ bᴹ h) (transω (ty-is e) (Glued-says gᴹ)) (fstω h) (fstω e))

    glue-with-is : (h' : Fits-of gᴹ (as-top gᴹ tᴹ) (both _ bᴹ)) (e' : with-ty Xᴷ ≡ω glued-type (gluing-of gᴹ)) → _≡ω_ {A = Whole-tm (with-con Γᴹ) (with-ty Xᴷ)} (both _ glue-with) (glue-of gᴹ (as-top gᴹ tᴹ) (both _ bᴹ) h' e')
    glue-with-is h' e' = tm-at-is Xᴷ (glue-of gᴹ (as-top gᴹ tᴹ) (both _ bᴹ) h' e') (glue-of-syn gᴹ tᴹ bᴹ (fits-are gᴹ tᴹ bᴹ h) (transω (ty-is e) (Glued-says gᴹ)) (fstω h) (fstω e))

opaque
  unfolding glue-of under-of

  unglue-of-glue : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) {t : Tm (Γ ▷F face g) (on g)} {b : Tm Γ (under g)} (tᴹ : Tmᴹ (Γᴹ ▷Fᴹ faceᴹ gᴹ) (onᴹ gᴹ) t) (bᴹ : Tmᴹ Γᴹ (underᴹ gᴹ) b) (h : Fits-of gᴹ (as-top gᴹ tᴹ) (both _ bᴹ))
    {X : Whole-ty (with-con Γᴹ) i} {D : Ty Γ i} {Dᴷ : Tyᴹ Γᴹ i D} (e e' : X ≡ω glued-type (gluing-of gᴹ)) (d : with-ty Dᴷ ≡ω under-of (gluing-of gᴹ)) (d' : Dᴷ is underᴹ gᴹ [ idᴹ ]Tᴹ) →
    unglue-of (gluing-of gᴹ) {X} {with-ty Dᴷ} (glue-of gᴹ (as-top gᴹ tᴹ) (both _ bᴹ) h e) e' d ≡ω both _ (_[_]ᴹ_ {Aᴹ = underᴹ gᴹ} {Bᴹ = Dᴷ} bᴹ idᴹ d')
  unglue-of-glue {Γᴹ = Γᴹ} gᴹ tᴹ bᴹ h e e' d d' = unglue-glued {Γᵛ = with-con Γᴹ} (gluing-of gᴹ) (as-top gᴹ tᴹ) (both _ bᴹ) h e e' d
unglue-with-glue : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) {X D : Ty Γ i} {Xᴷ : Tyᴹ Γᴹ i X} {Dᴷ : Tyᴹ Γᴹ i D} {t : Tm (Γ ▷F face g) (on g)} {b : Tm Γ (under g)}
  (tᴹ : Tmᴹ (Γᴹ ▷Fᴹ faceᴹ gᴹ) (onᴹ gᴹ) t) (bᴹ : Tmᴹ Γᴹ (underᴹ gᴹ) b) (h : Fitsᴹ gᴹ {t} {b} tᴹ bᴹ) (e e' : Xᴷ is Glued-with gᴹ) (d : Dᴷ is underᴹ gᴹ) (d' : Dᴷ is underᴹ gᴹ [ idᴹ ]Tᴹ) →
  unglue-with gᴹ {Xᴷ = Xᴷ} {Dᴷ} (glue-with gᴹ {Xᴷ = Xᴷ} tᴹ bᴹ h e) e' d ≡ω _[_]ᴹ_ {Aᴹ = underᴹ gᴹ} {Bᴹ = Dᴷ} bᴹ idᴹ d'
unglue-with-glue {Γᴹ = Γᴹ} gᴹ {Xᴷ = Xᴷ} {Dᴷ} tᴹ bᴹ h e e' d d' = value-of {Aᴷ = Dᴷ} (transω (unglue-with-is gᴹ {Xᴷ = Xᴷ} {Dᴷ} (glue-with gᴹ {Xᴷ = Xᴷ} tᴹ bᴹ h e) e' d x₀ d₀)
  (transω (congω (λ u → unglue-of (gluing-of gᴹ) {with-ty Xᴷ} {with-ty Dᴷ} u x₀ d₀) (glue-with-is gᴹ {Xᴷ = Xᴷ} tᴹ bᴹ h e h₀ x₀)) (unglue-of-glue gᴹ tᴹ bᴹ h₀ {Dᴷ = Dᴷ} x₀ x₀ d₀ d')))
  where
  h₀ = fits-are gᴹ tᴹ bᴹ h
  x₀ = transω (ty-is e) (Glued-says gᴹ)
  d₀ = transω (ty-is d) (under-is gᴹ)
-- Replacing variables
module _ {Γ Δ : Con} {i : Nat} {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {g : Gluing Γ i} {σ : Sub Δ Γ} {σᴹ : Subᴹ Δᴹ Γᴹ σ} {gᴹ : Gluingᴹ Γᴹ g} {xᴹ : Sourceᴹ Δᴹ (source g [ σ ]ˢ)} (x : MovedSource σᴹ (sourceᴹ gᴹ) xᴹ) (k : Keeps (faceᴹ gᴹ) σᴹ)
    (v : Arrowᴹ (onᴹ gᴹ [ upF {rᴹ = faceᴹ gᴹ} σᴹ k ]Tᴹ) (underᴹ gᴹ [ σᴹ ]Tᴹ [ pFᴹ ]Tᴹ) is Arrowᴹ (onᴹ gᴹ) (underᴹ gᴹ [ pFᴹ {rᴹ = faceᴹ gᴹ} ]Tᴹ) [ upF {rᴹ = faceᴹ gᴹ} σᴹ k ]Tᴹ)
    (q : Givesᴹ xᴹ (faceᴹ gᴹ [ σᴹ ]Iᴹ) (onᴹ gᴹ [ upF {rᴹ = faceᴹ gᴹ} σᴹ k ]Tᴹ) (underᴹ gᴹ [ σᴹ ]Tᴹ)
      (_[_]ᴹ_ {Aᴹ = Arrowᴹ (onᴹ gᴹ) (underᴹ gᴹ [ pFᴹ {rᴹ = faceᴹ gᴹ} ]Tᴹ)} {Bᴹ = Arrowᴹ (onᴹ gᴹ [ upF {rᴹ = faceᴹ gᴹ} σᴹ k ]Tᴹ) (underᴹ gᴹ [ σᴹ ]Tᴹ [ pFᴹ ]Tᴹ)} (mapᴹ gᴹ) (upF {rᴹ = faceᴹ gᴹ} σᴹ k) v)) where
  hᴹ : Gluingᴹ Δᴹ (g [ σ ]ᴳ)
  hᴹ = gluingᴹ xᴹ (faceᴹ gᴹ [ σᴹ ]Iᴹ) (onᴹ gᴹ [ upF {rᴹ = faceᴹ gᴹ} σᴹ k ]Tᴹ) (underᴹ gᴹ [ σᴹ ]Tᴹ)
    (_[_]ᴹ_ {Aᴹ = Arrowᴹ (onᴹ gᴹ) (underᴹ gᴹ [ pFᴹ {rᴹ = faceᴹ gᴹ} ]Tᴹ)} {Bᴹ = Arrowᴹ (onᴹ gᴹ [ upF {rᴹ = faceᴹ gᴹ} σᴹ k ]Tᴹ) (underᴹ gᴹ [ σᴹ ]Tᴹ [ pFᴹ ]Tᴹ)} (mapᴹ gᴹ) (upF {rᴹ = faceᴹ gᴹ} σᴹ k) v) q

  top-moved : {t : Tm (Γ ▷F face g) (on g)} → Tmᴹ (Γᴹ ▷Fᴹ faceᴹ gᴹ) (onᴹ gᴹ) t → Tmᴹ (Δᴹ ▷Fᴹ faceᴹ gᴹ [ σᴹ ]Iᴹ) (onᴹ gᴹ [ upF {rᴹ = faceᴹ gᴹ} σᴹ k ]Tᴹ) (t [ _↑F {r = face g} σ ] refl)
  top-moved tᴹ = _[_]ᴹ_ {Aᴹ = onᴹ gᴹ} {Bᴹ = onᴹ gᴹ [ upF {rᴹ = faceᴹ gᴹ} σᴹ k ]Tᴹ} tᴹ (upF {rᴹ = faceᴹ gᴹ} σᴹ k) refl

  below-moved : {b : Tm Γ (under g)} → Tmᴹ Γᴹ (underᴹ gᴹ) b → Tmᴹ Δᴹ (underᴹ gᴹ [ σᴹ ]Tᴹ) (b [ σ ] refl)
  below-moved bᴹ = _[_]ᴹ_ {Aᴹ = underᴹ gᴹ} {Bᴹ = underᴹ gᴹ [ σᴹ ]Tᴹ} bᴹ σᴹ refl
  opaque
    unfolding glue-of move-gluing

    glue-of-moved : {t : Tm (Γ ▷F face g) (on g)} {b : Tm Γ (under g)} (tᴹ : Tmᴹ (Γᴹ ▷Fᴹ faceᴹ gᴹ) (onᴹ gᴹ) t) (bᴹ : Tmᴹ Γᴹ (underᴹ gᴹ) b) (h : Fits-of gᴹ (as-top gᴹ tᴹ) (both _ bᴹ)) {X : Whole-ty (with-con Γᴹ) i} {Y : Whole-ty (with-con Δᴹ) i} (e : X ≡ω glued-type (gluing-of gᴹ))
      (e' : Y ≡ω replaced X σᴹ) (h' : Fits-of hᴹ (as-top hᴹ (top-moved tᴹ)) (both _ (below-moved bᴹ))) (e'' : Y ≡ω glued-type (gluing-of hᴹ)) →
      replaced-tm X (glue-of gᴹ (as-top gᴹ tᴹ) (both _ bᴹ) h e) σᴹ e' ≡ω glue-of hᴹ (as-top hᴹ (top-moved tᴹ)) (both _ (below-moved bᴹ)) h' e''
    glue-of-moved tᴹ bᴹ h {X} {Y} e e' h' e'' = glue-moved {Γᵛ = with-con Γᴹ} {Δᵛ = with-con Δᴹ} (gluing-of gᴹ) (with-sub σᴹ) (gives-of q) (source-moved x)
      (arrows-moved (onᴹ gᴹ) (underᴹ gᴹ [ pFᴹ {rᴹ = faceᴹ gᴹ} ]Tᴹ) (upF {rᴹ = faceᴹ gᴹ} σᴹ k) v (mapᴹ gᴹ)) {X} {Y} (as-top gᴹ tᴹ) (both _ bᴹ) h e e' h' e''
  glue-with-[] : {X : Ty Γ i} {Y : Ty Δ i} {Xᴷ : Tyᴹ Γᴹ i X} {Yᴷ : Tyᴹ Δᴹ i Y} {t : Tm (Γ ▷F face g) (on g)} {b : Tm Γ (under g)} {tᴹ : Tmᴹ (Γᴹ ▷Fᴹ faceᴹ gᴹ) (onᴹ gᴹ) t} {bᴹ : Tmᴹ Γᴹ (underᴹ gᴹ) b}
    (h : Fitsᴹ gᴹ {t} {b} tᴹ bᴹ) (e : Xᴷ is Glued-with gᴹ) (e' : Yᴷ is Xᴷ [ σᴹ ]Tᴹ) (h' : Fitsᴹ hᴹ {t [ _↑F {r = face g} σ ] refl} {b [ σ ] refl} (top-moved tᴹ) (below-moved bᴹ)) (e'' : Yᴷ is Glued-with hᴹ) →
    _[_]ᴹ_ {Aᴹ = Xᴷ} {Bᴹ = Yᴷ} (glue-with gᴹ {Xᴷ = Xᴷ} tᴹ bᴹ h e) σᴹ e' ≡ω glue-with hᴹ {Xᴷ = Yᴷ} (top-moved tᴹ) (below-moved bᴹ) h' e''
  glue-with-[] {Xᴷ = Xᴷ} {Yᴷ} {tᴹ = tᴹ} {bᴹ} h e e' h' e'' = value-of {Aᴷ = Yᴷ} (transω (tm-moved σᴹ Xᴷ Yᴷ (glue-with gᴹ {Xᴷ = Xᴷ} tᴹ bᴹ h e) e' y₀)
    (transω (congω (λ u → replaced-tm (with-ty Xᴷ) u σᴹ y₀) (glue-with-is gᴹ {Xᴷ = Xᴷ} tᴹ bᴹ h e h₀ x₀))
    (transω (glue-of-moved tᴹ bᴹ h₀ x₀ y₀ h₁ x₁) (symω (glue-with-is hᴹ {Xᴷ = Yᴷ} (top-moved tᴹ) (below-moved bᴹ) h' e'' h₁ x₁)))))
    where
    y₀ = ty-moved σᴹ Xᴷ Yᴷ e'
    h₀ = fits-are gᴹ tᴹ bᴹ h
    x₀ = transω (ty-is e) (Glued-says gᴹ)
    h₁ = fits-are hᴹ (top-moved tᴹ) (below-moved bᴹ) h'
    x₁ = transω (ty-is e'') (Glued-says hᴹ)
