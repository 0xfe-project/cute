module Kernel.Admitted where

open import Equality
open import Fragment.Contexts using (Nat)
open import Kernel.Heff hiding (Int; each)
open import Kernel.Worlds using (nothing)
open import Kernel.Meanings
open import Kernel.EvalCorrect using (Holds; yields; refuses; stops)
open import Kernel.ConversionCorrect using (implied)
open import Kernel.Covered
open import Kernel.AdmitCorrect
open import Kernel.Examples
open import Kernel.Whole
import Kernel.WholeMeanings as W
import Kernel.Level as K
open import Kernel.Syntax hiding (nothing)
open import Kernel.Value
open import Kernel.Check using (admit)

-- If the kernel admits a definition, and its type and its term are covered, then the term has the type by the rules of the whole language. What
-- the names in it stand for is translated too.
definition-right : ∀ {means} fuel ctx n count a b → Context.faces ctx ≡ [] → Right-globals means (Context.globals ctx) → Covered a → Covered b →
  Holds (λ _ → ∀ at → W.Typed (whole-definitions means) count a b at) (admit fuel ctx (Definition n count a b))
definition-right {means} fuel ctx n count a b no-faces G c d = implied (λ h at → by (h at)) (typed-right fuel ctx n count a b no-faces G c d)
  where
  by : ∀ {at} → Typed means count a b at → W.Typed (whole-definitions means) count a b at
  by (typed {A = A} {t} h k) = W.typed (whole-right means h) (whole-right means k)

-- Before the first definition, no name means anything.
nothing-named : W.Definitions
nothing-named = record { entry = λ _ _ → W.nothing }

-- If the kernel admits a covered definition when there are no others, then its term has its type.
typed-if-admitted : ∀ a b → Covered a → Covered b → admits a b ≡ True → ∀ at → W.Typed nothing-named 0 a b at
typed-if-admitted a b c d h = by h (definition-right (enough 30) emptyContext "example" 0 a b refl none-right c d)
  where
  by : ∀ {run : Run Context} {P : Set} → came-to-an-end run ≡ True → Holds (λ _ → P) run → P
  by h (yields p) = p
  by () refuses
  by () stops

-- The kernel admits these definitions, and their terms have their types: the function that gives back an element of any type,
same-element-typed : ∀ at → W.Typed nothing-named 0 same-element-type (Lam x (Lam x (Var 0))) at
same-element-typed = typed-if-admitted _ _ refl refl same-element

-- the same for types, the path that stays at a type,
same-type-typed : ∀ at → W.Typed nothing-named 0 (Pi x types types) (Lam x (Var 0)) at
same-type-typed = typed-if-admitted _ _ refl refl the-same

constant-path-typed : ∀ at → W.Typed nothing-named 0 (Pi x types (PathP "i" types (Var 0) (Var 0))) (Lam x (PLam "i" (Var 1))) at
constant-path-typed = typed-if-admitted _ _ refl refl constant-path

-- a part of a pair, with both types in one universe or not,
second-of-pair-typed : ∀ at → W.Typed nothing-named 0 (Pi x (Sigma x types types) types) (Lam x (Snd (Var 0))) at
second-of-pair-typed = typed-if-admitted _ _ refl refl second-of-pair

type-with-element-typed : ∀ at → W.Typed nothing-named 0 (Pi x (Sigma x types (Var 0)) types) (Lam x (Fst (Var 0))) at
type-with-element-typed = typed-if-admitted _ _ refl refl type-with-element

-- and a path between types, and its start.
path-of-types-typed : ∀ at → W.Typed nothing-named 0 types-path (PLam "i" types) at
path-of-types-typed = typed-if-admitted _ _ refl refl path-of-types

type-at-start-typed : ∀ at → W.Typed nothing-named 0 (Univ (K.fixed 1)) start-of-path at
type-at-start-typed = typed-if-admitted _ _ refl refl type-at-start
