import Cubes.Decisions

module Moving.GluedTypes (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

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

same-kans : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {X Y : Tyᴹ Γᴹ i A} → with-kan X ≡ω with-kan Y → X ≡ω Y
same-kans refl = refl

kans-are : {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} {X : Tyᴹ Γᴹ i A} {Y : Tyᴹ Γᴹ i B} → with-kan X ≡ω with-kan Y → X is Y
kans-are refl = refl

moved-kan : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {σ : Sub Δ Γ} (σᴹ : Subᴹ Δᴹ Γᴹ σ) {A : Ty Γ i} (X : Tyᴹ Γᴹ i A) (Y : Whole-kan (with-con Γᴹ) i) → with-kan X ≡ω Y → with-kan (X [ σᴹ ]Tᴹ) ≡ω Y [ σᴹ ]ʷ
moved-kan σᴹ X Y refl = refl
opaque
  unfolding gluing-of move-gluing

  -- The glued type of a gluing together with its values
  glued-of : {Γᴹ : Conᴹ Γ} → Whole-gluing (with-con Γᴹ) i → Whole-kan (with-con Γᴹ) i
  glued-of {Γᴹ = Γᴹ} g = kind-from {Γᵛ = with-con Γᴹ} (sourceᵛ g)

  glued-type : {Γᴹ : Conᴹ Γ} → Whole-gluing (with-con Γᴹ) i → Whole-ty (with-con Γᴹ) i
  glued-type {Γᴹ = Γᴹ} g = Gluedᵛ {Γᵛ = with-con Γᴹ} g

  glued-of-type : {Γᴹ : Conᴹ Γ} (g : Whole-gluing (with-con Γᴹ) i) → plain (glued-of g) ≡ω glued-type g
  glued-of-type {Γᴹ = Γᴹ} g = kind-type {Γᵛ = with-con Γᴹ} (givesᵛ g)

  glued-type-syn : {Γᴹ : Conᴹ Γ} (g : Whole-gluing (with-con Γᴹ) i) → Whole-ty.syn (glued-type g) ≡ Glued (plain-gluing g)
  glued-type-syn {Γᴹ = Γᴹ} g = syn-Glued {Γᵛ = with-con Γᴹ} {g = g}

  glued-of-moved : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {σ : Sub Δ Γ} (σᴹ : Subᴹ Δᴹ Γᴹ σ) (g : Whole-gluing (with-con Γᴹ) i) → glued-of g [ σᴹ ]ʷ ≡ω glued-of (move-gluing σᴹ g)
  glued-of-moved {Γᴹ = Γᴹ} {Δᴹ} σᴹ g = kind-moved {Γᵛ = with-con Γᴹ} {Δᵛ = with-con Δᴹ} (sourceᵛ g) (with-sub σᴹ)
  glued-of-reached : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) (f : Reached gᴹ) → glued-of (gluing-of gᴹ) ≡ω with-kan (onᴹ gᴹ [ _,Fᴹ_ {rᴹ = faceᴹ gᴹ} idᴹ f ]Tᴹ)
  glued-of-reached {Γᴹ = Γᴹ} gᴹ f = kind-reached {Γᵛ = with-con Γᴹ} (gives-of (givesᴹ gᴹ)) (fstω f)
kan-syn : {Γᴹ : Conᴹ Γ} {X : Whole-kan (with-con Γᴹ) i} {Y : Whole-ty (with-con Γᴹ) i} → plain X ≡ω Y → Whole-kan.syn X ≡ Whole-ty.syn Y
kan-syn refl = refl

Glued-syn : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) → Whole-kan.syn (glued-of (gluing-of gᴹ)) ≡ Glued g
Glued-syn {Γᴹ = Γᴹ} gᴹ = trans (kan-syn {Γᴹ = Γᴹ} {X = glued-of (gluing-of gᴹ)} {glued-type (gluing-of gᴹ)} (glued-of-type (gluing-of gᴹ))) (trans (glued-type-syn (gluing-of gᴹ)) (cong Glued (gluing-syn gᴹ)))

opaque
  Glued-with : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} → Gluingᴹ Γᴹ g → Tyᴹ Γᴹ i (Glued g)
  Glued-with gᴹ = kan-at (glued-of (gluing-of gᴹ)) (Glued-syn gᴹ)

  Glued-with-is : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) → with-kan (Glued-with gᴹ) ≡ω glued-of (gluing-of gᴹ)
  Glued-with-is gᴹ = kan-at-is (glued-of (gluing-of gᴹ)) (Glued-syn gᴹ)

plain-type : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {X : Tyᴹ Γᴹ i A} {Y : Whole-kan (with-con Γᴹ) i} → with-kan X ≡ω Y → with-ty X ≡ω plain Y
plain-type refl = refl

-- The elements of this type are the values of the glued type.
Glued-says : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) → with-ty (Glued-with gᴹ) ≡ω glued-type (gluing-of gᴹ)
Glued-says gᴹ = transω (plain-type (Glued-with-is gᴹ)) (glued-of-type (gluing-of gᴹ))

Glued-with-[] : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {g : Gluing Γ i} {σ : Sub Δ Γ} {σᴹ : Subᴹ Δᴹ Γᴹ σ} {gᴹ : Gluingᴹ Γᴹ g} {hᴹ : Gluingᴹ Δᴹ (g [ σ ]ᴳ)} → Moved σᴹ gᴹ hᴹ → Glued-with gᴹ [ σᴹ ]Tᴹ ≡ω Glued-with hᴹ
Glued-with-[] {σᴹ = σᴹ} {gᴹ} {hᴹ} m = same-kans (transω (moved-kan σᴹ (Glued-with gᴹ) (glued-of (gluing-of gᴹ)) (Glued-with-is gᴹ))
  (transω (glued-of-moved σᴹ (gluing-of gᴹ)) (transω (congω glued-of (symω (gluing-moved m))) (symω (Glued-with-is hᴹ)))))

Glued-with-reached : {Γᴹ : Conᴹ Γ} {g : Gluing Γ i} (gᴹ : Gluingᴹ Γᴹ g) (f : Reached gᴹ) → Glued-with gᴹ is onᴹ gᴹ [ _,Fᴹ_ {rᴹ = faceᴹ gᴹ} idᴹ f ]Tᴹ
Glued-with-reached gᴹ f = kans-are (transω (Glued-with-is gᴹ) (glued-of-reached gᴹ f))
