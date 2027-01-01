open import Cubes.Decisions

module Moving.GluedLaws (decisions : Decisions) where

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
open import Cubes.KanTypes using (raw)
import Cubes.Splits
import Cubes.Contexts
open import Moving.Base
open import Moving.Whole
open import Moving.Faces decisions
open import Moving.Numbers decisions using (numbers)
open import Moving.Functions decisions
open import Moving.Pairs decisions
open import Moving.Paths decisions
open import Moving.Universes decisions
open import Moving.Transport decisions
open import Moving.NumberCompositions decisions using (compositions)
open import Moving.Equivalences decisions
open import Moving.Maps decisions
open import Moving.Carried decisions
open import Valued.Contexts
open import Valued.GivenSource decisions
open import Valued.Faces
open import Valued.Moves using (Kan; Whole-kan; type-of; _[_]ᴷᵛ; transpᵛ)
open import Valued.Equivalences decisions
open import Valued.Gluings decisions
open import Valued.Carrying decisions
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
open import Moving.Gluings decisions
open import Moving.GluingMoves decisions
open import Moving.Placed
open import Moving.Said
open import Syntax.Glued
open import Valued.GluedType decisions
open import Valued.GluedKinds decisions
open import Valued.Glue decisions
open import Valued.GlueOperations decisions
open import Valued.GluedWhole decisions
open import Model.Sorts using (Σω; _,_)
open import Moving.GluedTypes decisions
open import Valued.Gluing decisions
open import Valued.GluedTerms decisions using (glueᵛ)
open import Moving.GlueOperations decisions
open import Moving.Compositions decisions using (comp-with; terms-are)
import Model.Universes
open import Syntax.Universes
open Model.Universes sorts substitutions contexts
open Universes universes
open Compositions compositions
open import Moving.GlueLaws decisions
open import Cubes.KanUniverse using (codeʷ)
open import Valued.Codes
open import Valued.UniverseType decisions using (Uᴷ)
open import Valued.UniverseLaws decisions
open import Valued.GluedTypes decisions using (Compositionᴷ)
open import Valued.Joins using (compᵛ; same-terms; sides-startᵛ)
import Valued.Joins as J
open import Moving.GlueReached decisions
open import Moving.UniverseLaws decisions

gluedTypes : GluedTypes
gluedTypes = record
  { Gluedᴹ = λ gᴹ → Glued-with gᴹ
  ; Glued[]ᴹ = λ {σᴹ = σᴹ} {gᴹ} {hᴹ} m → Glued-with-[] {σᴹ = σᴹ} {gᴹ} {hᴹ} m
  ; Glued-reachedᴹ = λ gᴹ f → Glued-with-reached gᴹ f
  ; unglueᴹ = λ gᴹ {Xᴹ = Xᴷ} {Dᴷ} tᴹ e d → unglue-with gᴹ {Xᴷ = Xᴷ} {Dᴷ} tᴹ e d
  ; unglue[]ᴹ = λ {σᴹ = σᴹ} {gᴹ} {hᴹ} m {Xᴹ = Xᴷ} {Dᴷ} {Yᴷ} {tᴹ = tᴹ} e d e' e'' d' → unglue-with-[] {σᴹ = σᴹ} {gᴹ} {hᴹ} m {Xᴷ = Xᴷ} {Dᴷ} {Yᴷ} {tᴹ = tᴹ} e d e' e'' d'
  ; glueᴹ = λ gᴹ {Xᴹ = Xᴷ} tᴹ bᴹ h e → glue-with gᴹ {Xᴷ = Xᴷ} tᴹ bᴹ h e
  ; glue[]ᴹ = λ {σᴹ = σᴹ} {gᴹ} {xᴹ} x k v q {Xᴹ = Xᴷ} {Yᴷ} {tᴹ = tᴹ} {bᴹ} h e e' h' e'' → glue-with-[] {σᴹ = σᴹ} {gᴹ} {xᴹ} x k v q {Xᴷ = Xᴷ} {Yᴷ} {tᴹ = tᴹ} {bᴹ} h e e' h' e''
  ; unglue-glueᴹ = λ gᴹ {Xᴹ = Xᴷ} {Dᴷ} tᴹ bᴹ h e e' d d' → unglue-with-glue gᴹ {Xᴷ = Xᴷ} {Dᴷ} tᴹ bᴹ h e e' d d'
  ; glue-reachedᴹ = λ gᴹ tᴹ bᴹ h f → glue-with-reached gᴹ tᴹ bᴹ h f
  ; unglue-reachedᴹ = λ gᴹ tᴹ e → unglue-with-reached gᴹ tᴹ e
  ; glue-unglueᴹ = λ gᴹ tᴹ e → glue-with-unglue gᴹ tᴹ e
  ; transp-Uᴹ = λ {Dᴹ = Dᴷ} rᴹ c a tᴹ d d' → transp-in-U {Dᴷ = Dᴷ} rᴹ c a tᴹ d d'
  ; comp-Uᴹ = λ {Xᴹ = Xᴷ} rᴹ sᴹ c Aᴹ Bᴹ k m b e w b' n g → comp-of-elements {Xᴷ = Xᴷ} g Aᴹ Bᴹ m b e (elements-are (Uᴹ _ [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ) Aᴹ w (sides-in-U sᴹ _)) (elements-at Bᴹ (U-is _))
  }
