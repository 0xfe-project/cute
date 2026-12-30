module Closed where

open import Model
open import Closed.Base using (sorts; substitutions)
open import Closed.Contexts using (contexts)
open import Closed.Functions using (functions)
open import Closed.Paths using (paths)
open import Closed.Numbers using (numbers)
open import Closed.Universes using (universes)

-- Every closed term is computable.
closed-model : Model
closed-model = record
  { sorts = sorts
  ; substitutions = substitutions
  ; contexts = contexts
  ; functions = functions
  ; paths = paths
  ; numbers = numbers
  ; universes = universes
  }
