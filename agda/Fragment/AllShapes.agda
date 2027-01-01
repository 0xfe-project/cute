module Fragment.AllShapes where

open import Fragment.Contexts
open import Fragment.Model
open import Fragment.Shapes
open import Fragment.FunctionShapes
open import Fragment.PairShapes
open import Fragment.PathShapes
open import Fragment.UniverseShapes

-- Every rule of the smaller language holds for shapes, seen from any context.
model : Con → Model
model Ω = record { sorts = sorts Ω ; substitutions = substitutions Ω ; contexts = contexts Ω ; places = places Ω ; functions = functions-model Ω ; pairs = pairs-model Ω ; paths = paths-model Ω ; universes = universes-model Ω }
