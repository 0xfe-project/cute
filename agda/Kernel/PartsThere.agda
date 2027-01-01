module Kernel.PartsThere where

open import Equality
open import Fragment.Contexts
open import Fragment.Places
open import Fragment.EqualParts
open import Kernel.Parts

nothing-follows : {P : Prop} → Never → P
nothing-follows ()

-- The assumption holds in every context.
everywhere : Equal-parts-in Γ
everywhere = record
  { of-functions = of-functions ; of-pairs = of-pairs ; of-paths = of-paths
  ; functions-apart = λ e → nothing-follows (functions-apart e)
  ; pairs-apart = λ e → nothing-follows (pairs-apart e)
  ; paths-apart = λ e → nothing-follows (paths-apart e) }
