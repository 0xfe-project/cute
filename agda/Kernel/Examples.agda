module Kernel.Examples where

open import Equality using (_≡_; refl)
open import Fragment.Contexts using (Nat; zero; suc)
open import Kernel.Heff
open import Kernel.Level
open import Kernel.Syntax
open import Kernel.Value
open import Kernel.Check

-- The translated kernel runs in Agda. It admits some definitions and refuses others, so the theorems about what it admits are not about nothing.
enough : Nat → Fuel
enough zero = none
enough (suc n) = more (enough n)

came-to-an-end : Run Context → Bool
came-to-an-end (done _) = True
came-to-an-end _ = False

admits : Term → Term → Bool
admits a b = came-to-an-end (admit (enough 30) emptyContext (Definition "example" 0 a b))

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

-- The function that gives back an element of any type, and a type with an element. Their two parts are in different universes.
same-element-type : Term
same-element-type = Pi x types (Pi x (Var 0) (Var 1))

same-element : admits same-element-type (Lam x (Lam x (Var 0))) ≡ True
same-element = refl

type-with-element : admits (Pi x (Sigma x types (Var 0)) types) (Lam x (Fst (Var 0))) ≡ True
type-with-element = refl

-- The type of that function is in the larger one of the two universes, and not in the smaller one.
in-larger-universe : admits (Univ (fixed 1)) same-element-type ≡ True
in-larger-universe = refl

not-in-smaller-universe : admits types same-element-type ≡ False
not-in-smaller-universe = refl

types-path : Term
types-path = PathP "i" (Univ (fixed 1)) types types

-- The path that stays at the types, and the start of that path, where the kernel has to find out what the path is
path-of-types : admits types-path (PLam "i" types) ≡ True
path-of-types = refl

start-of-path : Term
start-of-path = Let (explicit "path") types-path (PLam "i" types) (PApp (Var 0) types types DimZero)

type-at-start : admits (Univ (fixed 1)) start-of-path ≡ True
type-at-start = refl
