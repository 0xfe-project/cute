import Cubes.Decisions

module Moving.GlueReached (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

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
open import Moving.GlueLaws Variables decisions

-- What the operations of glued types do on the face
opaque
  unfolding glue-of under-of

  glue-of-reached : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) {t : Tm (Γ ▷F face g) (on g)} {b : Tm Γ (under g)} (tᴹ : Tmᴹ (Γᴹ ▷Fᴹ faceᴹ gᴹ) (onᴹ gᴹ) t) (bᴹ : Tmᴹ Γᴹ (underᴹ gᴹ) b) (h : Fits-of gᴹ (as-top gᴹ tᴹ) (both _ bᴹ)) (f : Reached gᴹ)
    {X : Ty Γ i} (Xᴷ : Tyᴹ Γᴹ i X) (e : with-ty Xᴷ ≡ω glued-type (gluing-of gᴹ)) (e' : Xᴷ is onᴹ gᴹ [ _,Fᴹ_ {rᴹ = faceᴹ gᴹ} idᴹ f ]Tᴹ) →
    glue-of gᴹ (as-top gᴹ tᴹ) (both _ bᴹ) h {with-ty Xᴷ} e ≡ω both _ (_[_]ᴹ_ {Aᴹ = onᴹ gᴹ} {Bᴹ = Xᴷ} tᴹ (_,Fᴹ_ {rᴹ = faceᴹ gᴹ} idᴹ f) e')
  glue-of-reached {Γᴹ = Γᴹ} gᴹ tᴹ bᴹ h f Xᴷ e e' = glued-reached {Γᵛ = with-con Γᴹ} (gluing-of gᴹ) (as-top gᴹ tᴹ) (both _ bᴹ) h (fstω f) e (ty-is e')
  fits-below : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) {X : Ty Γ i} {Xᴷ : Tyᴹ Γᴹ i X} {t : Tm Γ X} (tᴹ : Tmᴹ Γᴹ Xᴷ t) (e : with-ty Xᴷ ≡ω glued-type (gluing-of gᴹ)) (e' : onᴹ gᴹ is Xᴷ [ pFᴹ {rᴹ = faceᴹ gᴹ} ]Tᴹ)
    {b : Whole-tm (with-con Γᴹ) (with-ty (underᴹ gᴹ))} → b ≡ω unglue-of (gluing-of gᴹ) (both _ tᴹ) e (under-is gᴹ) → Fits-of gᴹ (as-top gᴹ (_[_]ᴹ_ {Aᴹ = Xᴷ} {Bᴹ = onᴹ gᴹ} tᴹ (pFᴹ {rᴹ = faceᴹ gᴹ}) e')) b
  fits-below {Γᴹ = Γᴹ} gᴹ tᴹ e e' refl = unglued-reached {Γᵛ = with-con Γᴹ} (gluing-of gᴹ) (both _ tᴹ) e (ty-is e')
  glue-of-unglue : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) {X : Ty Γ i} {Xᴷ : Tyᴹ Γᴹ i X} {t : Tm Γ X} (tᴹ : Tmᴹ Γᴹ Xᴷ t) (e : with-ty Xᴷ ≡ω glued-type (gluing-of gᴹ)) (e' : onᴹ gᴹ is Xᴷ [ pFᴹ {rᴹ = faceᴹ gᴹ} ]Tᴹ)
    {b : Whole-tm (with-con Γᴹ) (with-ty (underᴹ gᴹ))} → b ≡ω unglue-of (gluing-of gᴹ) (both _ tᴹ) e (under-is gᴹ) → (h : Fits-of gᴹ (as-top gᴹ (_[_]ᴹ_ {Aᴹ = Xᴷ} {Bᴹ = onᴹ gᴹ} tᴹ (pFᴹ {rᴹ = faceᴹ gᴹ}) e')) b) →
    glue-of gᴹ (as-top gᴹ (_[_]ᴹ_ {Aᴹ = Xᴷ} {Bᴹ = onᴹ gᴹ} tᴹ (pFᴹ {rᴹ = faceᴹ gᴹ}) e')) b h e ≡ω both _ tᴹ
  glue-of-unglue {Γᴹ = Γᴹ} gᴹ tᴹ e e' p h = glued-unglued {Γᵛ = with-con Γᴹ} (gluing-of gᴹ) (both _ tᴹ) e (ty-is e') p h
glue-with-reached : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) {t : Tm (Γ ▷F face g) (on g)} {b : Tm Γ (under g)} (tᴹ : Tmᴹ (Γᴹ ▷Fᴹ faceᴹ gᴹ) (onᴹ gᴹ) t) (bᴹ : Tmᴹ Γᴹ (underᴹ gᴹ) b) (h : Fitsᴹ gᴹ {t} {b} tᴹ bᴹ) (f : Reached gᴹ) →
  Same (Glued-with gᴹ) (glue-with gᴹ {Xᴷ = Glued-with gᴹ} tᴹ bᴹ h refl) (_[_]ᴹ_ {Aᴹ = onᴹ gᴹ} {Bᴹ = Glued-with gᴹ} tᴹ (_,Fᴹ_ {rᴹ = faceᴹ gᴹ} idᴹ f) (Glued-with-reached gᴹ f))
glue-with-reached gᴹ tᴹ bᴹ h f = parts-of {Aᴷ = Glued-with gᴹ} (transω (glue-with-is gᴹ {Xᴷ = Glued-with gᴹ} tᴹ bᴹ h refl (fits-are gᴹ tᴹ bᴹ h) (Glued-says gᴹ))
  (glue-of-reached gᴹ tᴹ bᴹ (fits-are gᴹ tᴹ bᴹ h) f (Glued-with gᴹ) (Glued-says gᴹ) (Glued-with-reached gᴹ f)))

module _ {Γ : Con} {i : Nat} {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) {t : Tm Γ (Glued g)} (tᴹ : Tmᴹ Γᴹ (Glued-with gᴹ) t) (e : onᴹ gᴹ is Glued-with gᴹ [ pFᴹ {rᴹ = faceᴹ gᴹ} ]Tᴹ) where
  private
    above = _[_]ᴹ_ {Aᴹ = Glued-with gᴹ} {Bᴹ = onᴹ gᴹ} tᴹ (pFᴹ {rᴹ = faceᴹ gᴹ}) e
    below = unglue-with gᴹ {Xᴷ = Glued-with gᴹ} {underᴹ gᴹ} tᴹ refl refl
    below-is = unglue-with-is gᴹ {Xᴷ = Glued-with gᴹ} {underᴹ gᴹ} tᴹ refl refl (Glued-says gᴹ) (under-is gᴹ)
    meets = fits-below gᴹ {Xᴷ = Glued-with gᴹ} tᴹ (Glued-says gᴹ) e below-is

  unglue-with-reached : Fitsᴹ gᴹ {t [ pF ] fstω e} {unglue {g = g} t refl refl} above below
  unglue-with-reached = fits-back gᴹ above below meets

  glue-with-unglue : Same (Glued-with gᴹ) (glue-with gᴹ {Xᴷ = Glued-with gᴹ} above below unglue-with-reached refl) tᴹ
  glue-with-unglue = parts-of {Aᴷ = Glued-with gᴹ} (transω (glue-with-is gᴹ {Xᴷ = Glued-with gᴹ} above below unglue-with-reached refl meets (Glued-says gᴹ)) (glue-of-unglue gᴹ {Xᴷ = Glued-with gᴹ} tᴹ (Glued-says gᴹ) e below-is meets))
