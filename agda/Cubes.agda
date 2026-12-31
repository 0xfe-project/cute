module Cubes where

open import Model
open import Cubes.Base using (sorts; substitutions)
open import Cubes.Contexts using (contexts)
open import Cubes.Faces using (places; faces)
open import Cubes.Functions using (functions)
open import Cubes.Pairs using (pairs)
open import Cubes.Sums using (sums)
open import Cubes.Small using (small)
open import Cubes.Paths using (paths)
open import Cubes.Numbers using (numbers)
open import Cubes.Compositions using (compositions)
open import Cubes.Universes using (universes)

-- Every term over a cube is computable, and stays so when places are replaced.
cube-model : Model
cube-model = record
  { sorts = sorts
  ; substitutions = substitutions
  ; contexts = contexts
  ; places = places
  ; faces = faces
  ; functions = functions
  ; pairs = pairs
  ; sums = sums
  ; small = small
  ; paths = paths
  ; numbers = numbers
  ; compositions = compositions
  ; universes = universes
  }
