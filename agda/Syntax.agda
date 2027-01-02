module Syntax where

open import Syntax.Contexts public
open import Syntax.Places public
open import Syntax.Faces public
open import Syntax.Always public
open import Syntax.Functions public
open import Syntax.Pairs public
open import Syntax.Sums public
open import Syntax.Small public
open import Syntax.Paths public
open import Syntax.Numbers public
open import Syntax.Universes public
open import Syntax.Marked public
open import Syntax.Kan public
open import Syntax.Glued public
open import Syntax.FunctionTransport public using (transp-Π)
open import Syntax.FunctionCompositions public using (comp-Π)
open import Syntax.PairOperations public using (transp-Σ; comp-Σ)
open import Syntax.PathOperations public using (transp-Path; comp-Path)
open import Syntax.RaisedOperations public using (transp-Up; comp-Up)
open import Syntax.MarkedOperations public using (transp-Marked; comp-Marked)
open import Syntax.SumOperations public using (transp-inl; transp-inr; comp-inl; comp-inr)
open import Syntax.SmallOperations public
open import Syntax.NumberOperations public using (transp-ℕ; comp-ze; comp-su)
open import Syntax.GluedCompositions public using (comp-Glued)
open import Syntax.GluedTransport public using (transp-given; transp-composed)
