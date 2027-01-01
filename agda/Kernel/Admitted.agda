module Kernel.Admitted where

open import Equality
open import Fragment.Contexts
open import Fragment.Paths
open import Fragment.Universes
open import Kernel.Heff hiding (Int; each; accepted)
open import Kernel.Worlds
open import Kernel.Meanings
open import Kernel.Parts using (Never)
open import Kernel.EvalCorrect
open import Kernel.ConversionCorrect using (implied)
open import Kernel.CheckCorrect
open import Kernel.AdmitCorrect
open import Kernel.Examples
open import Kernel.Whole
import Kernel.WholeMeanings as W
import Kernel.Level as K
open import Kernel.Syntax hiding (Con; nothing)
open import Kernel.Value
open import Kernel.Eval hiding (second; Found)
open import Kernel.Check hiding (Entry)

-- If the kernel admits a definition, all of whose parts are covered, its term has its type by the rules of the whole language. What the names
-- in it stand for is translated too.
definition-right : ∀ {means} fuel ctx n count a b → Context.faces ctx ≡ [] → Right-globals means (Context.globals ctx) → Within-type means count a → Within means count a b →
  Holds (λ _ → ∀ at → W.Typed (whole-definitions means) count a b at) (admit fuel ctx (Definition n count a b))
definition-right {means} fuel ctx n count a b no-faces G A-within B-within = implied (λ h at → by (h at)) (typed-right fuel ctx n count a b no-faces G A-within B-within)
  where
  by : ∀ {at} → Typed means count a b at → W.Typed (whole-definitions means) count a b at
  by (typed {A = A} {t} h k) = W.typed (whole-right means h) (whole-right means k)

-- Before the first definition, no name means anything.
at-first : Definitions
at-first = record { entry = λ _ _ → nothing }

nothing-named : W.Definitions
nothing-named = record { entry = λ _ _ → W.nothing }

-- If the kernel admits a definition when there are no others, and all parts of it are covered, then its term has its type.
typed-if-admitted : ∀ a b → Within-type at-first 0 a → Within at-first 0 a b → admits a b ≡ True → ∀ at → W.Typed nothing-named 0 a b at
typed-if-admitted a b A-within B-within h = by h (definition-right (enough 30) emptyContext "example" 0 a b refl none-right A-within B-within)
  where
  by : ∀ {run : Run Context} {P : Set} → came-to-an-end run ≡ True → Holds (λ _ → P) run → P
  by h (yields p) = p
  by () refuses
  by () stops

private
  number : ∀ {m n : Nat} → suc m ≡ suc n → m ≡ n
  number refl = refl

  size-of-types : ∀ {means count at} {S : Entries Γ} {A : Ty Γ i} → Term-is means count at S types (type A) → i ≡ 1
  size-of-types (univ-is _ e) = number (same-size e)

  size-of-paths : ∀ {means count at} {S : Entries Γ} {A : Ty Γ i} → Term-is means count at S (PathP "i" types (Var 0) (Var 0)) (type A) → i ≡ 1
  size-of-paths (path-is {A = A} h _ _ e) = trans (number (same-size e)) (size-of-types {A = A} h)

  size-of-pairs : ∀ {means count at} {S : Entries Γ} {A : Ty Γ i} → Term-is means count at S (Sigma x types types) (type A) → i ≡ 1
  size-of-pairs (sigma-is {A = A} h _ e) = trans (number (same-size e)) (size-of-types {A = A} h)

  one-size : i ≡ 1 → j ≡ 1 → (i == j) ≡ False → Nowhere
  one-size a b e = by (apart a b e)
    where
    apart : ∀ {i j} → i ≡ 1 → j ≡ 1 → (i == j) ≡ False → Never
    apart refl refl ()
    by : Never → Nowhere
    by ()

-- The kernel admits these definitions, and their terms have their types: the function that gives back its argument, the path that stays at a
-- type, and the second part of a pair.
same-type-typed : ∀ at → W.Typed nothing-named 0 (Pi x types types) (Lam x (Var 0)) at
same-type-typed = typed-if-admitted _ _
  (λ where
    _ (mixed-functions {A = A} {B} h k e) → one-size (size-of-types {A = A} h) (size-of-types {A = B} k) e
    _ (in-domain ())
    _ (in-codomain _ ()))
  (λ where
    _ _ (not-inferred ())
    _ _ (in-function-body _ (not-inferred ())))
  the-same

constant-path-typed : ∀ at → W.Typed nothing-named 0 (Pi x types (PathP "i" types (Var 0) (Var 0))) (Lam x (PLam "i" (Var 1))) at
constant-path-typed = typed-if-admitted _ _
  (λ where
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

second-of-pair-typed : ∀ at → W.Typed nothing-named 0 (Pi x (Sigma x types types) types) (Lam x (Snd (Var 0))) at
second-of-pair-typed = typed-if-admitted _ _
  (λ where
    _ (mixed-functions {A = A} {B} h k e) → one-size (size-of-pairs {A = A} h) (size-of-types {A = B} k) e
    _ (in-domain (mixed-pairs {A = A} {B} h k e)) → one-size (size-of-types {A = A} h) (size-of-types {A = B} k) e
    _ (in-domain (in-first-type ()))
    _ (in-domain (in-second-type _ ()))
    _ (in-codomain _ ()))
  (λ where
    _ _ (not-inferred ())
    _ _ (in-function-body _ (not-inferred (under-snd ()))))
  second-of-pair

-- The path that stays at the types, and the start of that path, where the kernel has to find out what the path is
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

path-of-types-typed : ∀ at → W.Typed nothing-named 0 types-path (PLam "i" types) at
path-of-types-typed = typed-if-admitted _ _ (λ _ → types-path-covered) (λ _ _ → path-covered) path-of-types

start-of-path : Term
start-of-path = Let (explicit "path") types-path (PLam "i" types) (PApp (Var 0) types types DimZero)

type-at-start : admits (Univ (K.fixed 1)) start-of-path ≡ True
type-at-start = refl

type-at-start-typed : ∀ at → W.Typed nothing-named 0 (Univ (K.fixed 1)) start-of-path at
type-at-start-typed = typed-if-admitted _ _ (λ _ ())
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
