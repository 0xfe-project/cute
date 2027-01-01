module Fragment.Model where

open import Equality
open import Fragment.Contexts
open import Fragment.Places
open import Fragment.Functions
open import Fragment.Pairs
open import Fragment.Paths
open import Fragment.Universes
open import Fragment.Model.Sorts
import Fragment.Model.Substitutions as V
import Fragment.Model.Contexts as W
import Fragment.Model.Lifting as L
import Fragment.Model.Places as R
import Fragment.Model.Functions as F
import Fragment.Model.Pairs as Q
import Fragment.Model.Paths as P
import Fragment.Model.Universes as Z

-- What has to be given to prove something about the whole smaller language
record Model : Setω₂ where
  field
    sorts : Sorts
    substitutions : V.Substitutions sorts
    contexts : W.Contexts sorts substitutions
    places : R.Places sorts substitutions contexts
    functions : F.Functions sorts substitutions contexts
    pairs : Q.Pairs sorts substitutions contexts
    paths : P.Paths sorts substitutions contexts
    universes : Z.Universes sorts substitutions contexts
