module Valued.PairFamilies (Variables : Prop) where

open import Syntax.Contexts
open import Valued.Contexts Variables
open import Valued.Pairs Variables
open import Valued.Moves Variables
open import Valued.Families Variables

Pairsᵛ : Familyᵛ Γᵛ i → Tyᵛ Γᵛ i
Pairsᵛ F = Σᵛ (type-of (domᵛ F)) (type-of (codᵛ F))
