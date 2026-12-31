module Model where

open import Equality
open import Model.Sorts
open import Model.Substitutions using (Substitutions)
open import Model.Contexts using (Contexts)
open import Model.Places using (Places)
open import Model.Faces using (Faces)
open import Model.Functions using (Functions)
open import Model.Paths using (Paths)
open import Model.Numbers using (Numbers)
open import Model.Universes using (Universes)

record Model : Setω₂ where
  field
    sorts : Sorts
    substitutions : Substitutions sorts
    contexts : Contexts sorts substitutions
    places : Places sorts substitutions contexts
    faces : Faces sorts substitutions contexts places
    functions : Functions sorts substitutions contexts
    paths : Paths sorts substitutions contexts
    numbers : Numbers sorts substitutions contexts
    universes : Universes sorts substitutions contexts
