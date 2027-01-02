module Model where

open import Equality
open import Model.Sorts
open import Model.Substitutions using (Substitutions)
open import Model.Contexts using (Contexts)
open import Model.Places using (Places)
open import Model.Faces using (Faces)
open import Model.Always using (Always)
open import Model.Functions using (Functions)
open import Model.Pairs using (Pairs)
open import Model.Sums using (Sums)
open import Model.Small using (Small)
open import Model.Paths using (Paths)
open import Model.Numbers using (Numbers)
open import Model.Transport using (Transport)
open import Model.Compositions using (Compositions)
open import Model.Universes using (Universes)
open import Model.Marked using (MarkedTypes)
open import Model.Gluings using (GluedTypes)

record Model : Setω₂ where
  field
    sorts : Sorts
    substitutions : Substitutions sorts
    contexts : Contexts sorts substitutions
    places : Places sorts substitutions contexts
    faces : Faces sorts substitutions contexts places
    throughout : Always sorts substitutions contexts places faces
    functions : Functions sorts substitutions contexts
    pairs : Pairs sorts substitutions contexts
    sums : Sums sorts substitutions contexts
    small : Small sorts substitutions contexts
    paths : Paths sorts substitutions contexts
    numbers : Numbers sorts substitutions contexts
    transport : Transport sorts substitutions contexts places faces
    compositions : Compositions sorts substitutions contexts places faces numbers
    universes : Universes sorts substitutions contexts
    marked : MarkedTypes sorts substitutions contexts
    glued : GluedTypes sorts substitutions contexts places faces functions pairs paths numbers transport compositions universes
