module Cubes where

open import Model
open import Decided using (decisions)
open import Moving.Base using (sorts; substitutions; contexts)
open import Moving.Faces decisions using (places; faces; throughout)
open import Moving.Functions decisions using (functions)
open import Moving.Pairs decisions using (pairs)
open import Moving.Sums decisions using (sums)
open import Moving.Small decisions using (small)
open import Moving.Paths decisions using (paths)
open import Moving.Numbers decisions using (numbers)
open import Moving.Transport decisions using (transport)
open import Moving.NumberCompositions decisions using (compositions)
open import Moving.Universes decisions using (universes)
open import Moving.GluedLaws decisions using (gluedTypes)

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
  ; glued = gluedTypes
  }
