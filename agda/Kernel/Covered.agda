module Kernel.Covered where

open import Equality
open import Kernel.Heff
open import Kernel.Syntax

-- A program is proved correct if it has no types of paths, or no transport. Carrying a path needs composition, which is not covered.
data Uses : Set where
  paths-only transport-only : Uses

data With-paths : Uses → Set where
  with-paths : With-paths paths-only

data With-transport : Uses → Set where
  with-transport : With-transport transport-only

has-paths : Uses → Bool
has-paths paths-only = True
has-paths transport-only = False

has-transport : Uses → Bool
has-transport paths-only = False
has-transport transport-only = True

paths-allowed : ∀ u → has-paths u ≡ True → With-paths u
paths-allowed paths-only e = with-paths

transport-allowed : ∀ u → has-transport u ≡ True → With-transport u
transport-allowed transport-only e = with-transport

-- The terms that the theorems about the kernel are about. A term is covered if it has none of the forms that give False here, at any depth.
-- The kernel refuses a term with a hole or a metavariable.
covered : Uses → Term → Bool
covered uses (Var _) = True
covered uses (Const _ _) = True
covered uses (Meta _) = True
covered uses (Univ _) = True
covered uses (Pi _ a b) = covered uses a && covered uses b
covered uses (Lam _ b) = covered uses b
covered uses (App _ f u) = covered uses f && covered uses u
covered uses (Sigma _ a b) = covered uses a && covered uses b
covered uses (Tuple a b) = covered uses a && covered uses b
covered uses (Fst u) = covered uses u
covered uses (Snd u) = covered uses u
covered uses (PathP _ a u v) = has-paths uses && (covered uses a && (covered uses u && covered uses v))
covered uses (PLam _ b) = covered uses b
covered uses (PApp t u v r) = covered uses t && (covered uses u && (covered uses v && covered uses r))
covered uses DimZero = True
covered uses DimOne = True
covered uses (DimMeet r s) = covered uses r && covered uses s
covered uses (DimJoin r s) = covered uses r && covered uses s
covered uses (DimNegate r) = covered uses r
covered uses (Let _ a u b) = covered uses a && (covered uses u && covered uses b)
covered uses (Transp _ a r u) = has-transport uses && (covered uses a && (covered uses r && covered uses u))
covered uses (HComp _ _ _ _) = False
covered uses (Glue _ _ _) = False
covered uses (GlueElement _ _ _) = False
covered uses (Unglue _ _) = False
covered uses (Data _ _ _) = False
covered uses (Con _ _ _ _ _ _) = False
covered uses (Elim _ _ _ _ _ _ _) = False
covered uses (Numeral _ _) = False

Covered : Uses → Term → Prop
Covered u t = covered u t ≡ True

left-part : ∀ a {b} → (a && b) ≡ True → a ≡ True
left-part True e = refl

right-part : ∀ a {b} → (a && b) ≡ True → b ≡ True
right-part True e = e
