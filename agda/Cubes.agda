module Cubes (Variables : Prop) where

open import Model
open import Decided Variables using (decisions)
open import Moving.Base Variables using (sorts; substitutions; contexts)
open import Moving.Faces Variables decisions using (places; faces; throughout)
open import Moving.Functions Variables decisions using (functions)
open import Moving.Pairs Variables decisions using (pairs)
open import Moving.Sums Variables decisions using (sums)
open import Moving.Small Variables decisions using (small)
open import Moving.Paths Variables decisions using (paths)
open import Moving.Numbers Variables decisions using (numbers)
open import Moving.Transport Variables decisions using (transport)
open import Moving.NumberCompositions Variables decisions using (compositions)
open import Moving.Universes Variables decisions using (universes)
open import Moving.Marked Variables decisions using (marked-types)
open import Moving.GluedLaws Variables decisions using (gluedTypes)

-- Every term over a cube is computable, and stays so when places are replaced. Every type says how its elements are
-- carried along lines and how their sides are composed.
cube-model : Model
cube-model = record
  { sorts = sorts
  ; substitutions = substitutions
  ; contexts = contexts
  ; places = places
  ; faces = faces
  ; throughout = throughout
  ; functions = functions
  ; pairs = pairs
  ; sums = sums
  ; small = small
  ; paths = paths
  ; numbers = numbers
  ; transport = transport
  ; compositions = compositions
  ; universes = universes
  ; marked = marked-types
  ; glued = gluedTypes
  }
