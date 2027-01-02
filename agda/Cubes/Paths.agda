module Cubes.Paths (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Paths
open import Model.Sorts using (Σω; fst; snd; _,_; fstω)
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Model.Paths sorts substitutions contexts
open import Cubes.Points Variables
open import Cubes.Extensionality Variables

operations : PathOperations
operations = record
  { Pathᴹ = λ Aᴹ xᴹ yᴹ → Pathᶜ Aᴹ xᴹ yᴹ
  ; alongᴹ = λ {Aᴹ = Aᴹ} {xᴹ = xᴹ} {yᴹ = yᴹ} tᴹ a b e → along-of {Aᴹ = Aᴹ} {xᴹ = xᴹ} {yᴹ} tᴹ a b e
  ; pointᴹ = λ {Aᴹ = Aᴹ} {xᴹ = xᴹ} {yᴹ = yᴹ} tᴹ e rᴹ d → point-of {Aᴹ = Aᴹ} {xᴹ = xᴹ} {yᴹ = yᴹ} tᴹ e rᴹ d
  }

opaque
  unfolding along-of point-of

  laws : PathLaws operations
  laws = record
    { Path[]ᴹ = λ a b → refl
    ; along[]ᴹ = λ { f g refl refl a' b' refl refl e'' → refl }
    ; point[]ᴹ = λ { f g refl refl refl e'' d' → refl }
    ; Pathβᴹ = λ { refl refl refl e' refl → refl }
    ; point-startᴹ = λ {Aᴹ = Aᴹ} {xᴹ} {yᴹ} {tᴹ = tᴹ} e d d' → starts {Aᴹ = Aᴹ} {xᴹ = xᴹ} {yᴹ} tᴹ e d d'
    ; point-finishᴹ = λ {Aᴹ = Aᴹ} {xᴹ} {yᴹ} {tᴹ = tᴹ} e d d' → finishes {Aᴹ = Aᴹ} {xᴹ = xᴹ} {yᴹ} tᴹ e d d'
    }

extensionality : PathExtensionality operations
extensionality = record
  { Pathηᴹ = λ {Aᴹ = Aᴹ} {xᴹ} {yᴹ} {tᴹ = tᴹ} f g e d a b → through-newest {Aᴹ = Aᴹ} {xᴹ = xᴹ} {yᴹ} tᴹ e d a b
  }

paths : Paths
paths = record { operations = operations ; laws = laws ; extensionality = extensionality }
