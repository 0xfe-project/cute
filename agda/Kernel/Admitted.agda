module Kernel.Admitted where

open import Equality
open import Syntax.Contexts
open import Syntax.Paths
open import Syntax.Universes
open import WithoutTypes using (No-face)
open import Kernel.Heff hiding (Int; each; accepted)
open import Kernel.Worlds
open import Kernel.Meanings
open import Kernel.Parts
open import Kernel.EvalCorrect
open import Kernel.PartsThere using (without-variables)
open import Kernel.CheckCorrect
open import Kernel.AdmitCorrect
open import Kernel.Examples
import Kernel.Level as K
open import Kernel.Syntax hiding (Con; nothing)
open import Kernel.Value
open import Kernel.Eval hiding (second; Found)
open import Kernel.Check hiding (Entry)

-- Before the first definition, no name means anything.
at-first : Bool → Definitions
at-first variables = record { entry = λ _ _ → nothing ; with-variables = variables }

-- There is a type that the term a stands for, and the term b stands for an element of it.
data Typed-term (count : Nat) (a b : Term) (at : Nat → Nat) : Set where
  typed-term : (means : Definitions) → ∀ {i} {A : Ty ◇ i} {t : Tm ◇ A} → Term-is means count at [] a (type A) → Term-is means count at [] b (element A t) →
    Typed-term count a b at

private
  typed-if-admitted : ∀ {variables n count a b} {run : Run Context} → came-to-an-end run ≡ True → Holds (Extended (at-first variables) n count a b) run →
    ∀ at → Typed-term count a b at
  typed-if-admitted {n = n} {count} {a} {b} h (yields (extended means _ _ typed defined _)) at = by (typed at) (defined at)
    where
    by : Typed-by means n count a at → Defined-by means n count b at → Typed-term count a b at
    by (typed-by {A = A} {t} e h) k = typed-term means {A = A} {t} h (taken (Term-is means count at [] b) e k)
  typed-if-admitted () refuses
  typed-if-admitted () stops

-- If the kernel admits a definition when there are no others, and all parts of it are covered, then its term has its type. This needs the
-- assumption about equal parts for the contexts that have no faces.
typed-with-variables : (∀ {Γ} → No-face Γ → Equal-parts-in Γ) → ∀ a b → Within-type (at-first True) 0 a → Within (at-first True) 0 a b → admits a b ≡ True →
  ∀ at → Typed-term 0 a b at
typed-with-variables parts a b A-within B-within h =
  typed-if-admitted h (admit-right (λ n → parts (no-face n)) (enough 30) emptyContext "example" 0 a b refl none-right A-within B-within)

-- For a definition that binds no variables for elements of types, there is no assumption. Here types of functions and pairs count as not covered.
typed-with-places : ∀ a b → Within-type (at-first False) 0 a → Within (at-first False) 0 a b → admits a b ≡ True → ∀ at → Typed-term 0 a b at
typed-with-places a b A-within B-within h =
  typed-if-admitted h (admit-right without-variables (enough 30) emptyContext "example" 0 a b refl none-right A-within B-within)

private
  number : ∀ {m n : Nat} → suc m ≡ suc n → m ≡ n
  number refl = refl

  size-of-types : ∀ {means count at} {S : Entries Γ} {A : Ty Γ i} → Term-is means count at S types (type A) → i ≡ 1
  size-of-types (univ-is _ e) = number (same-size e)

  size-of-paths : ∀ {means count at} {S : Entries Γ} {A : Ty Γ i} → Term-is means count at S (PathP "i" types (Var 0) (Var 0)) (type A) → i ≡ 1
  size-of-paths (path-is {A = A} h _ _ e) = trans (number (same-size e)) (size-of-types {A = A} h)

  size-of-pairs : ∀ {means count at} {S : Entries Γ} {A : Ty Γ i} → Term-is means count at S (Sigma x types types) (type A) → i ≡ 1
  size-of-pairs (sigma-is {A = A} _ h _ e) = trans (number (same-size e)) (size-of-types {A = A} h)

  one-size : i ≡ 1 → j ≡ 1 → (i == j) ≡ False → Nowhere
  one-size a b e = by (apart a b e)
    where
    apart : ∀ {i j} → i ≡ 1 → j ≡ 1 → (i == j) ≡ False → Never
    apart refl refl ()
    by : Never → Nowhere
    by ()

-- The kernel admits these three definitions, and their terms have their types if the assumption holds: the function that gives back its
-- argument, the path that stays at a type, and the second part of a pair.
module _ (parts : ∀ {Γ} → No-face Γ → Equal-parts-in Γ) where
  same-type-typed : ∀ at → Typed-term 0 (Pi x types types) (Lam x (Var 0)) at
  same-type-typed = typed-with-variables parts _ _
    (λ where
      _ (functions-beyond ())
      _ (mixed-functions {A = A} {B} h k e) → one-size (size-of-types {A = A} h) (size-of-types {A = B} k) e
      _ (in-domain ())
      _ (in-codomain _ ()))
    (λ where
      _ _ (not-inferred ())
      _ _ (in-function-body _ (not-inferred ())))
    the-same

  constant-path-typed : ∀ at → Typed-term 0 (Pi x types (PathP "i" types (Var 0) (Var 0))) (Lam x (PLam "i" (Var 1))) at
  constant-path-typed = typed-with-variables parts _ _
    (λ where
      _ (functions-beyond ())
      _ (mixed-functions {A = A} {B} h k e) → one-size (size-of-types {A = A} h) (size-of-paths {A = B} k) e
      _ (in-domain ())
      _ (in-codomain _ (in-line ()))
      _ (in-codomain _ (in-start _ (not-inferred ())))
      _ (in-codomain _ (in-finish _ (not-inferred ()))))
    (λ where
      _ _ (not-inferred ())
      _ _ (in-function-body _ (not-inferred ()))
      _ _ (in-function-body _ (in-path-body _ (not-inferred ()))))
    constant-path

  second-of-pair-typed : ∀ at → Typed-term 0 (Pi x (Sigma x types types) types) (Lam x (Snd (Var 0))) at
  second-of-pair-typed = typed-with-variables parts _ _
    (λ where
      _ (functions-beyond ())
      _ (mixed-functions {A = A} {B} h k e) → one-size (size-of-pairs {A = A} h) (size-of-types {A = B} k) e
      _ (in-domain (pairs-beyond ()))
      _ (in-domain (mixed-pairs {A = A} {B} h k e)) → one-size (size-of-types {A = A} h) (size-of-types {A = B} k) e
      _ (in-domain (in-first-type ()))
      _ (in-domain (in-second-type _ ()))
      _ (in-codomain _ ()))
    (λ where
      _ _ (not-inferred ())
      _ _ (in-function-body _ (not-inferred (under-snd ()))))
    second-of-pair

-- These two bind no variables for elements of types, so for them there is no assumption: the path that stays at a type, and the start of
-- that path, where the kernel has to find out what the path is.
types-path : Term
types-path = PathP "i" (Univ (K.fixed 1)) types types

path-of-types : admits types-path (PLam "i" types) ≡ True
path-of-types = refl

private
  types-path-covered : ∀ {means at} → Beyond means 0 at ([] {Entry ◇}) types-path → Nowhere
  types-path-covered (in-line ())
  types-path-covered (in-start _ (not-inferred ()))
  types-path-covered (in-finish _ (not-inferred ()))

  path-covered : ∀ {means at} {A : Ty ◇ i} → Beyond-as means 0 at [] (PLam "i" types) A → Nowhere
  path-covered (not-inferred ())
  path-covered (in-path-body _ (not-inferred ()))

path-of-types-typed : ∀ at → Typed-term 0 types-path (PLam "i" types) at
path-of-types-typed = typed-with-places _ _ (λ _ → types-path-covered) (λ _ _ → path-covered) path-of-types

start-of-path : Term
start-of-path = Let (explicit "path") types-path (PLam "i" types) (PApp (Var 0) types types DimZero)

type-at-start : admits (Univ (K.fixed 1)) start-of-path ≡ True
type-at-start = refl

type-at-start-typed : ∀ at → Typed-term 0 (Univ (K.fixed 1)) start-of-path at
type-at-start-typed = typed-with-places _ _ (λ _ ())
  (λ where
    _ _ (not-inferred (in-let-type b)) → types-path-covered b
    _ _ (not-inferred (in-let-term _ b)) → path-covered b
    _ _ (not-inferred (in-let-body _ _ b)) → start-covered b
    _ _ (in-let-body-as _ _ (not-inferred b)) → start-covered b)
  type-at-start
  where
  start-covered : ∀ {means at} {S : Entries ◇} → Beyond means 0 at S (PApp (Var 0) types types DimZero) → Nowhere
  start-covered (in-path ())
  start-covered (in-start-of-path _ (not-inferred ()))
  start-covered (in-finish-of-path _ (not-inferred ()))
