module Valued.PairFamilies where

open import Syntax.Contexts
open import Valued.Contexts
open import Valued.Pairs
open import Valued.Moves
open import Valued.Families

Pairsᵛ : Familyᵛ Γᵛ i → Tyᵛ Γᵛ i
Pairsᵛ F = Σᵛ (type-of (domᵛ F)) (type-of (codᵛ F))
