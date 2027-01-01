module Kernel.Examples where

open import Equality using (_≡_; refl)
open import Syntax.Contexts using (Nat; zero; suc)
open import Kernel.Heff
open import Kernel.Level
open import Kernel.Syntax
open import Kernel.Value
open import Kernel.Check

-- The translated kernel runs in Agda. It admits some definitions and refuses others, so the theorems about what it admits are not about nothing.
enough : Nat → Fuel
enough zero = none
enough (suc n) = more (enough n)

admits : Term → Term → Bool
admits a b = came-to-an-end (admit (enough 30) emptyContext (Definition "example" 0 a b))
  where
  came-to-an-end : Run Context → Bool
  came-to-an-end (done _) = True
  came-to-an-end _ = False

types : Term
types = Univ (fixed 0)

x : Binder
x = explicit "x"

the-same : admits (Pi x types types) (Lam x (Var 0)) ≡ True
the-same = refl

wrong-universe : admits (Pi x types types) (Lam x types) ≡ False
wrong-universe = refl

constant-path : admits (Pi x types (PathP "i" types (Var 0) (Var 0))) (Lam x (PLam "i" (Var 1))) ≡ True
constant-path = refl

wrong-end : admits (Pi x types (Pi x types (PathP "i" types (Var 0) (Var 1)))) (Lam x (Lam x (PLam "i" (Var 1)))) ≡ False
wrong-end = refl

second-of-pair : admits (Pi x (Sigma x types types) types) (Lam x (Snd (Var 0))) ≡ True
second-of-pair = refl
