module Model where

open import Equality
open import Model.Sorts
open import Model.Substitutions using (Substitutions)
open import Model.Contexts using (Contexts)
open import Model.Functions using (Functions)
open import Model.Paths using (Paths)
open import Model.Numbers using (Numbers)
open import Model.Universes using (Universes)

record Model : Setω₂ where
  field
    sorts : Sorts
    substitutions : Substitutions sorts
    contexts : Contexts sorts substitutions
    functions : Functions sorts substitutions contexts
    paths : Paths sorts substitutions contexts
    numbers : Numbers sorts substitutions contexts
    universes : Universes sorts substitutions contexts
