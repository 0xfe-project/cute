import Cubes.Decisions

module Moving.GlueOperations (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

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

opaque
  unfolding glued-of

  under-of : {Γᴹ : Conᴹ Γ} → Whole-gluing (with-con Γᴹ) i → Whole-ty (with-con Γᴹ) i
  under-of {Γᴹ = Γᴹ} g = type-of (belowᵛ g)

  under-is : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) → with-ty (underᴹ gᴹ) ≡ω under-of (gluing-of gᴹ)
  under-is gᴹ = refl

  unglue-of : {Γᴹ : Conᴹ Γ} (g : Whole-gluing (with-con Γᴹ) i) {X D : Whole-ty (with-con Γᴹ) i} → Whole-tm (with-con Γᴹ) X → X ≡ω glued-type g → D ≡ω under-of g → Whole-tm (with-con Γᴹ) D
  unglue-of {Γᴹ = Γᴹ} g {X} {D} t e d = unglue-from {Γᵛ = with-con Γᴹ} g {X} {D} t e d
  unglue-of-syn : {Γᴹ : Conᴹ Γ} (g : Whole-gluing (with-con Γᴹ) i) {h : Gluing Γ i} {X D : Whole-ty (with-con Γᴹ) i} (t : Whole-tm (with-con Γᴹ) X) (e : X ≡ω glued-type g) (d : D ≡ω under-of g) → plain-gluing g ≡ h → (e' : Whole-ty.syn X ≡ Glued h) (d' : Whole-ty.syn D ≡ under h) →
    Whole-tm.syn (unglue-of g t e d) ≡ unglue {g = h} (Whole-tm.syn t) e' d'
  unglue-of-syn {Γᴹ = Γᴹ} g t e d = unglue-syn {Γᵛ = with-con Γᴹ} g t e d
  unglue-of-moved : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {σ : Sub Δ Γ} (σᴹ : Subᴹ Δᴹ Γᴹ σ) (g : Whole-gluing (with-con Γᴹ) i) {h : Whole-gluing (with-con Δᴹ) i} → h ≡ω move-gluing σᴹ g → {X D : Whole-ty (with-con Γᴹ) i} {Y : Whole-ty (with-con Δᴹ) i} (t : Whole-tm (with-con Γᴹ) X)
    (e : X ≡ω glued-type g) (d : D ≡ω under-of g) (e' : Y ≡ω replaced D σᴹ) (e'' : replaced X σᴹ ≡ω glued-type h) (d' : Y ≡ω under-of h) → replaced-tm D (unglue-of g t e d) σᴹ e' ≡ω unglue-of h (replaced-tm X t σᴹ refl) e'' d'
  unglue-of-moved {Γᴹ = Γᴹ} {Δᴹ} σᴹ g p t e d e' e'' d' = unglue-moved {Γᵛ = with-con Γᴹ} {Δᵛ = with-con Δᴹ} g (with-sub σᴹ) p t e d e' e'' d'
opaque
  unglue-with : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) {X D : Ty Γ i} {Xᴷ : Tyᴹ Γᴹ i X} {Dᴷ : Tyᴹ Γᴹ i D} {t : Tm Γ X} → Tmᴹ Γᴹ Xᴷ t → (e : Xᴷ is Glued-with gᴹ) (d : Dᴷ is underᴹ gᴹ) → Tmᴹ Γᴹ Dᴷ (unglue {g = g} t (fstω e) (fstω d))
  unglue-with gᴹ {Dᴷ = Dᴷ} tᴹ e d = tm-at Dᴷ (unglue-of (gluing-of gᴹ) (both _ tᴹ) (transω (ty-is e) (Glued-says gᴹ)) (transω (ty-is d) (under-is gᴹ)))
    (unglue-of-syn (gluing-of gᴹ) (both _ tᴹ) (transω (ty-is e) (Glued-says gᴹ)) (transω (ty-is d) (under-is gᴹ)) (gluing-syn gᴹ) (fstω e) (fstω d))
  unglue-with-is : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) {X D : Ty Γ i} {Xᴷ : Tyᴹ Γᴹ i X} {Dᴷ : Tyᴹ Γᴹ i D} {t : Tm Γ X} (tᴹ : Tmᴹ Γᴹ Xᴷ t) (e : Xᴷ is Glued-with gᴹ) (d : Dᴷ is underᴹ gᴹ)
    (e' : with-ty Xᴷ ≡ω glued-type (gluing-of gᴹ)) (d' : with-ty Dᴷ ≡ω under-of (gluing-of gᴹ)) → _≡ω_ {A = Whole-tm (with-con Γᴹ) (with-ty Dᴷ)} (both _ (unglue-with gᴹ {Xᴷ = Xᴷ} {Dᴷ} tᴹ e d)) (unglue-of (gluing-of gᴹ) (both _ tᴹ) e' d')
  unglue-with-is gᴹ {Dᴷ = Dᴷ} tᴹ e d e' d' = tm-at-is Dᴷ (unglue-of (gluing-of gᴹ) (both _ tᴹ) e' d')
    (unglue-of-syn (gluing-of gᴹ) (both _ tᴹ) (transω (ty-is e) (Glued-says gᴹ)) (transω (ty-is d) (under-is gᴹ)) (gluing-syn gᴹ) (fstω e) (fstω d))
  opaque
    unfolding replaced-tm glued-of

    tm-moved : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {σ : Sub Δ Γ} (σᴹ : Subᴹ Δᴹ Γᴹ σ) {A : Ty Γ i} {B : Ty Δ i} (Aᴷ : Tyᴹ Γᴹ i A) (Bᴷ : Tyᴹ Δᴹ i B) {t : Tm Γ A} (tᴹ : Tmᴹ Γᴹ Aᴷ t) (e : Bᴷ is Aᴷ [ σᴹ ]Tᴹ) (e' : with-ty Bᴷ ≡ω replaced (with-ty Aᴷ) σᴹ) →
      _≡ω_ {A = Whole-tm (with-con Δᴹ) (with-ty Bᴷ)} (both _ (_[_]ᴹ_ {Aᴹ = Aᴷ} {Bᴹ = Bᴷ} tᴹ σᴹ e)) (replaced-tm (with-ty Aᴷ) (both t tᴹ) σᴹ e')
    tm-moved σᴹ Aᴷ Bᴷ tᴹ e e' = refl

    ty-moved : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {σ : Sub Δ Γ} (σᴹ : Subᴹ Δᴹ Γᴹ σ) {A : Ty Γ i} {B : Ty Δ i} (Aᴷ : Tyᴹ Γᴹ i A) (Bᴷ : Tyᴹ Δᴹ i B) → Bᴷ is Aᴷ [ σᴹ ]Tᴹ → with-ty Bᴷ ≡ω replaced (with-ty Aᴷ) σᴹ
    ty-moved σᴹ Aᴷ Bᴷ e = ty-is e

    replaced-is : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {σ : Sub Δ Γ} (σᴹ : Subᴹ Δᴹ Γᴹ σ) {A : Ty Γ i} (Aᴷ : Tyᴹ Γᴹ i A) → with-ty (Aᴷ [ σᴹ ]Tᴹ) ≡ω replaced (with-ty Aᴷ) σᴹ
    replaced-is σᴹ Aᴷ = refl
    unglue-at : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {σ : Sub Δ Γ} (σᴹ : Subᴹ Δᴹ Γᴹ σ) (h : Whole-gluing (with-con Δᴹ) i) {A : Ty Γ i} (Aᴷ : Tyᴹ Γᴹ i A) {t : Tm Γ A} (tᴹ : Tmᴹ Γᴹ Aᴷ t) {Y : Whole-ty (with-con Δᴹ) i} (e : replaced (with-ty Aᴷ) σᴹ ≡ω glued-type h) (e' : with-ty (Aᴷ [ σᴹ ]Tᴹ) ≡ω glued-type h) (d : Y ≡ω under-of h) →
      unglue-of h (replaced-tm (with-ty Aᴷ) (both t tᴹ) σᴹ refl) e d ≡ω unglue-of h (both _ (_[_]ᴹ_ {Aᴹ = Aᴷ} {Bᴹ = Aᴷ [ σᴹ ]Tᴹ} tᴹ σᴹ refl)) e' d
    unglue-at σᴹ h Aᴷ tᴹ e e' d = refl

unglue-with-[] : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {g : Gluing Γ i} {σ : Sub Δ Γ} {σᴹ : Subᴹ Δᴹ Γᴹ σ} {gᴹ : Gluingᴹ Γᴹ g} {hᴹ : Gluingᴹ Δᴹ (g [ σ ]ᴳ)} (m : Moved σᴹ gᴹ hᴹ)
  {X D : Ty Γ i} {Y : Ty Δ i} {Xᴷ : Tyᴹ Γᴹ i X} {Dᴷ : Tyᴹ Γᴹ i D} {Yᴷ : Tyᴹ Δᴹ i Y} {t : Tm Γ X} {tᴹ : Tmᴹ Γᴹ Xᴷ t} (e : Xᴷ is Glued-with gᴹ) (d : Dᴷ is underᴹ gᴹ) (e' : Yᴷ is Dᴷ [ σᴹ ]Tᴹ)
  (e'' : Xᴷ [ σᴹ ]Tᴹ is Glued-with hᴹ) (d' : Yᴷ is underᴹ hᴹ) → _[_]ᴹ_ {Aᴹ = Dᴷ} {Bᴹ = Yᴷ} (unglue-with gᴹ {Xᴷ = Xᴷ} {Dᴷ} tᴹ e d) σᴹ e' ≡ω unglue-with hᴹ {Xᴷ = Xᴷ [ σᴹ ]Tᴹ} {Yᴷ} (_[_]ᴹ_ {Aᴹ = Xᴷ} {Bᴹ = Xᴷ [ σᴹ ]Tᴹ} tᴹ σᴹ refl) e'' d'
unglue-with-[] {σᴹ = σᴹ} {gᴹ} {hᴹ} m {Xᴷ = Xᴷ} {Dᴷ} {Yᴷ} {tᴹ = tᴹ} e d e' e'' d' = value-of {Aᴷ = Yᴷ} (transω (tm-moved σᴹ Dᴷ Yᴷ (unglue-with gᴹ {Xᴷ = Xᴷ} {Dᴷ} tᴹ e d) e' y₀)
  (transω (congω (λ u → replaced-tm (with-ty Dᴷ) u σᴹ y₀) (unglue-with-is gᴹ {Xᴷ = Xᴷ} {Dᴷ} tᴹ e d x₀ d₀))
  (transω (unglue-of-moved σᴹ (gluing-of gᴹ) (gluing-moved m) (both _ tᴹ) x₀ d₀ y₀ (transω (symω (replaced-is σᴹ Xᴷ)) x₁) d₁)
  (transω (unglue-at σᴹ (gluing-of hᴹ) Xᴷ tᴹ (transω (symω (replaced-is σᴹ Xᴷ)) x₁) x₁ d₁) (symω (unglue-with-is hᴹ {Xᴷ = Xᴷ [ σᴹ ]Tᴹ} {Yᴷ} (_[_]ᴹ_ {Aᴹ = Xᴷ} {Bᴹ = Xᴷ [ σᴹ ]Tᴹ} tᴹ σᴹ refl) e'' d' x₁ d₁))))))
  where
  y₀ = ty-moved σᴹ Dᴷ Yᴷ e'
  x₀ = transω (ty-is e) (Glued-says gᴹ)
  d₀ = transω (ty-is d) (under-is gᴹ)
  x₁ = transω (ty-is e'') (Glued-says hᴹ)
  d₁ = transω (ty-is d') (under-is hᴹ)
base-moved : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) {b : Tm Γ (under g)} (bᴹ : Tmᴹ Γᴹ (underᴹ gᴹ) b) → Whole-tm (with-con (Γᴹ ▷Fᴹ faceᴹ gᴹ)) (with-ty (underᴹ gᴹ [ pFᴹ {rᴹ = faceᴹ gᴹ} ]Tᴹ))
base-moved gᴹ {b} bᴹ = both _ (_[_]ᴹ_ {Aᴹ = underᴹ gᴹ} {Bᴹ = underᴹ gᴹ [ pFᴹ {rᴹ = faceᴹ gᴹ} ]Tᴹ} bᴹ pFᴹ refl)

-- An element on the face and an element below that fit
opaque
  unfolding glued-of call-of

  Top : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} → Gluingᴹ Γᴹ g → Setω
  Top {Γᴹ = Γᴹ} gᴹ = Whole-tm (with-con (Γᴹ ▷Fᴹ faceᴹ gᴹ)) (with-ty (onᴹ gᴹ))

  as-top : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) {t : Tm (Γ ▷F face g) (on g)} → Tmᴹ (Γᴹ ▷Fᴹ faceᴹ gᴹ) (onᴹ gᴹ) t → Top gᴹ
  as-top gᴹ tᴹ = both _ tᴹ

  Fits-of : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) → Top gᴹ → Whole-tm (with-con Γᴹ) (with-ty (underᴹ gᴹ)) → Prop
  Fits-of {Γᴹ = Γᴹ} gᴹ t b = Fitsᵛ {Γᵛ = with-con Γᴹ} (gluing-of gᴹ) t b

  glue-of : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) (t : Top gᴹ) (b : Whole-tm (with-con Γᴹ) (with-ty (underᴹ gᴹ))) → Fits-of gᴹ t b → {X : Whole-ty (with-con Γᴹ) i} → X ≡ω glued-type (gluing-of gᴹ) → Whole-tm (with-con Γᴹ) X
  glue-of {Γᴹ = Γᴹ} gᴹ t b h {X} e = glueᵛ {Γᵛ = with-con Γᴹ} (gluing-of gᴹ) t b h {X} e
  fits-from : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) {t : Tm (Γ ▷F face g) (on g)} {b : Tm Γ (under g)} (tᴹ : Tmᴹ (Γᴹ ▷Fᴹ faceᴹ gᴹ) (onᴹ gᴹ) t) (bᴹ : Tmᴹ Γᴹ (underᴹ gᴹ) b) →
    call-of (onᴹ gᴹ) (underᴹ gᴹ [ pFᴹ {rᴹ = faceᴹ gᴹ} ]Tᴹ) (as-arrow (onᴹ gᴹ) (underᴹ gᴹ [ pFᴹ {rᴹ = faceᴹ gᴹ} ]Tᴹ) (both _ (mapᴹ gᴹ))) (both _ tᴹ) ≡ω base-moved gᴹ bᴹ → Fits-of gᴹ (as-top gᴹ tᴹ) (both _ bᴹ)
  fits-from gᴹ tᴹ bᴹ h = h
  fits-to : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) {t : Tm (Γ ▷F face g) (on g)} {b : Tm Γ (under g)} (tᴹ : Tmᴹ (Γᴹ ▷Fᴹ faceᴹ gᴹ) (onᴹ gᴹ) t) (bᴹ : Tmᴹ Γᴹ (underᴹ gᴹ) b) →
    Fits-of gᴹ (as-top gᴹ tᴹ) (both _ bᴹ) → call-of (onᴹ gᴹ) (underᴹ gᴹ [ pFᴹ {rᴹ = faceᴹ gᴹ} ]Tᴹ) (as-arrow (onᴹ gᴹ) (underᴹ gᴹ [ pFᴹ {rᴹ = faceᴹ gᴹ} ]Tᴹ) (both _ (mapᴹ gᴹ))) (both _ tᴹ) ≡ω base-moved gᴹ bᴹ
  fits-to gᴹ tᴹ bᴹ h = h
whole-of : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {Aᴷ : Tyᴹ Γᴹ i A} {t u : Tm Γ A} {tᴹ : Tmᴹ Γᴹ Aᴷ t} {uᴹ : Tmᴹ Γᴹ Aᴷ u} → Same Aᴷ tᴹ uᴹ → _≡ω_ {A = Whole-tm (with-con Γᴹ) (with-ty Aᴷ)} (both t tᴹ) (both u uᴹ)
whole-of refl = refl

fits-are : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) {t : Tm (Γ ▷F face g) (on g)} {b : Tm Γ (under g)} (tᴹ : Tmᴹ (Γᴹ ▷Fᴹ faceᴹ gᴹ) (onᴹ gᴹ) t) (bᴹ : Tmᴹ Γᴹ (underᴹ gᴹ) b) →
  Fitsᴹ gᴹ {t} {b} tᴹ bᴹ → Fits-of gᴹ (as-top gᴹ tᴹ) (both _ bᴹ)
fits-are gᴹ tᴹ bᴹ h = fits-from gᴹ tᴹ bᴹ (transω (symω (call-says (onᴹ gᴹ) (underᴹ gᴹ [ pFᴹ {rᴹ = faceᴹ gᴹ} ]Tᴹ) (mapᴹ gᴹ) tᴹ)) (whole-of {Aᴷ = underᴹ gᴹ [ pFᴹ {rᴹ = faceᴹ gᴹ} ]Tᴹ} h))

fits-back : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) {t : Tm (Γ ▷F face g) (on g)} {b : Tm Γ (under g)} (tᴹ : Tmᴹ (Γᴹ ▷Fᴹ faceᴹ gᴹ) (onᴹ gᴹ) t) (bᴹ : Tmᴹ Γᴹ (underᴹ gᴹ) b) →
  Fits-of gᴹ (as-top gᴹ tᴹ) (both _ bᴹ) → Fitsᴹ gᴹ {t} {b} tᴹ bᴹ
fits-back gᴹ tᴹ bᴹ h = parts-of {Aᴷ = underᴹ gᴹ [ pFᴹ {rᴹ = faceᴹ gᴹ} ]Tᴹ} (transω (call-says (onᴹ gᴹ) (underᴹ gᴹ [ pFᴹ {rᴹ = faceᴹ gᴹ} ]Tᴹ) (mapᴹ gᴹ) tᴹ) (fits-to gᴹ tᴹ bᴹ h))
same-glue-source : {x x' : Source Γ i} {r : Int Γ} {A : Ty (Γ ▷F r) i} {B : Ty Γ i} {m : Tm (Γ ▷F r) (Arrow A (B [ pF ]T))} {h : Gives x r A B m} {h' : Gives x' r A B m} → x ≡ x' → {X : Ty Γ i} {t : Tm (Γ ▷F r) A} {b : Tm Γ B}
  (f : Fits (gluing x r A B m h) t b) (e : X ≡ Glued (gluing x r A B m h)) (e' : X ≡ Glued (gluing x' r A B m h')) → glue {g = gluing x r A B m h} t b f e ≡ glue {g = gluing x' r A B m h'} t b f e'
same-glue-source refl f e e' = refl

opaque
  unfolding glue-of

  glue-of-syn : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) {t : Tm (Γ ▷F face g) (on g)} {b : Tm Γ (under g)} (tᴹ : Tmᴹ (Γᴹ ▷Fᴹ faceᴹ gᴹ) (onᴹ gᴹ) t) (bᴹ : Tmᴹ Γᴹ (underᴹ gᴹ) b) (h : Fits-of gᴹ (as-top gᴹ tᴹ) (both _ bᴹ)) {X : Whole-ty (with-con Γᴹ) i}
    (e : X ≡ω glued-type (gluing-of gᴹ)) (h' : Fits g t b) (e' : Whole-ty.syn X ≡ Glued g) → Whole-tm.syn (glue-of gᴹ (as-top gᴹ tᴹ) (both _ bᴹ) h e) ≡ glue {g = g} t b h' e'
  glue-of-syn {Γᴹ = Γᴹ} gᴹ tᴹ bᴹ h e h' e' = trans (glue-syn {Γᵛ = with-con Γᴹ} (gluing-of gᴹ) (as-top gᴹ tᴹ) (both _ bᴹ) h e) (same-glue-source (source-syn (sourceᴹ gᴹ)) h' _ e')
