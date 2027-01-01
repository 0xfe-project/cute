module Kernel.Covered where

open import Equality
open import Kernel.Heff
open import Kernel.Syntax

-- The terms that the theorems about the kernel are about. A term is covered if it has none of the forms that give False here, at any depth.
-- The kernel refuses a term with a hole or a metavariable.
covered : Term → Bool
covered (Var _) = True
covered (Const _ _) = True
covered (Meta _) = True
covered (Univ _) = True
covered (Pi _ a b) = covered a && covered b
covered (Lam _ b) = covered b
covered (App _ f u) = covered f && covered u
covered (Sigma _ a b) = covered a && covered b
covered (Tuple a b) = covered a && covered b
covered (Fst u) = covered u
covered (Snd u) = covered u
covered (PathP _ a u v) = covered a && (covered u && covered v)
covered (PLam _ b) = covered b
covered (PApp t u v r) = covered t && (covered u && (covered v && covered r))
covered DimZero = True
covered DimOne = True
covered (DimMeet r s) = covered r && covered s
covered (DimJoin r s) = covered r && covered s
covered (DimNegate r) = covered r
covered (Let _ a u b) = covered a && (covered u && covered b)
covered (Transp _ _ _ _) = False
covered (HComp _ _ _ _) = False
covered (Glue _ _ _) = False
covered (GlueElement _ _ _) = False
covered (Unglue _ _) = False
covered (Data _ _ _) = False
covered (Con _ _ _ _ _ _) = False
covered (Elim _ _ _ _ _ _ _) = False
covered (Numeral _ _) = False

Covered : Term → Prop
Covered t = covered t ≡ True

left-part : ∀ a {b} → (a && b) ≡ True → a ≡ True
left-part True e = refl

right-part : ∀ a {b} → (a && b) ≡ True → b ≡ True
right-part True e = e
