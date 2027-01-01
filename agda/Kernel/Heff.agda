module Kernel.Heff where

open import Agda.Builtin.Nat public using (_+_; _*_; _-_)
open import Agda.Builtin.Nat using (Nat; zero; suc; div-helper; mod-helper)
open import Equality

-- The parts of heff that the kernel uses, written by hand. A whole number is a natural number here. In the kernel, negative numbers
-- stand only for levels that are not known yet, and there are none in a finished term.
Int : Set
Int = Nat

data Bool : Set where
  True False : Bool

data Ordering : Set where
  LT EQ GT : Ordering

infixr 5 _∷_
data List (A : Set) : Set where
  [] : List A
  _∷_ : A → List A → List A

data Maybe (A : Set) : Set where
  Nothing : Maybe A
  Just : A → Maybe A

infixr 4 _,_
infixr 2 _×_
record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B
open _×_ public

infix 1 if_then_else_
if_then_else_ : {A : Set} → Bool → A → A → A
if True then x else y = x
if False then x else y = y

infix 1 case_less_equal_greater_
case_less_equal_greater_ : {A : Set} → Ordering → A → A → A → A
case LT less x equal y greater z = x
case EQ less x equal y greater z = y
case GT less x equal y greater z = z

not : Bool → Bool
not True = False
not False = True

infixr 3 _&&_
infixr 2 _||_
_&&_ _||_ : Bool → Bool → Bool
True && y = y
False && y = False
True || y = True
False || y = y

infixl 7 _/_ _%_
_/_ _%_ : Int → Int → Int
m / zero = zero
m / suc n = div-helper 0 n m n
m % zero = m
m % suc n = mod-helper 0 n m n

compare : Int → Int → Ordering
compare zero zero = EQ
compare zero (suc n) = LT
compare (suc m) zero = GT
compare (suc m) (suc n) = compare m n

infix 4 _<_ _>=_
_<_ _>=_ : Int → Int → Bool
m < n = case compare m n less True equal False greater False
m >= n = not (m < n)

max : Int → Int → Int
max m n = if m < n then n else m

and-both : {a b : Bool} {P : Prop} → (a && b) ≡ True → (a ≡ True → b ≡ True → P) → P
and-both {True} e f = f refl e

-- A type whose elements can be compared with ==. If the answer is True, they are the same.
record Eq (A : Set) : Set where
  infix 4 _==_
  field
    _==_ : A → A → Bool
    same : (x y : A) → (x == y) ≡ True → x ≡ y
open Eq {{...}} public

instance
  eq-number : Eq Nat
  eq-number = record { _==_ = equal ; same = equal-same }
    where
    equal : Nat → Nat → Bool
    equal zero zero = True
    equal (suc m) (suc n) = equal m n
    equal _ _ = False
    equal-same : (m n : Nat) → equal m n ≡ True → m ≡ n
    equal-same zero zero e = refl
    equal-same (suc m) (suc n) e = cong suc (equal-same m n e)

  eq-list : {A : Set} {{_ : Eq A}} → Eq (List A)
  eq-list {A} = record { _==_ = equal ; same = equal-same }
    where
    equal : List A → List A → Bool
    equal [] [] = True
    equal (x ∷ xs) (y ∷ ys) = (x == y) && equal xs ys
    equal _ _ = False
    equal-same : (xs ys : List A) → equal xs ys ≡ True → xs ≡ ys
    equal-same [] [] e = refl
    equal-same (x ∷ xs) (y ∷ ys) e = and-both {x == y} e λ a b → trans (cong (_∷ xs) (same x y a)) (cong (y ∷_) (equal-same xs ys b))

  eq-pair : {A B : Set} {{_ : Eq A}} {{_ : Eq B}} → Eq (A × B)
  eq-pair {A} {B} = record { _==_ = equal ; same = equal-same }
    where
    equal : A × B → A × B → Bool
    equal (a , b) (c , d) = (a == c) && (b == d)
    equal-same : (x y : A × B) → equal x y ≡ True → x ≡ y
    equal-same (a , b) (c , d) e = and-both {a == c} e λ p q → trans (cong (_, b) (same a c p)) (cong (c ,_) (same b d q))

maybe : {A B : Set} → B → (A → B) → Maybe A → B
maybe y f Nothing = y
maybe y f (Just x) = f x

infixr 5 _++_
_++_ : {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ xs ++ ys

-- The functions of heff's module List
module _ {A : Set} where
  list-any : (A → Bool) → List A → Bool
  list-any f [] = False
  list-any f (x ∷ xs) = f x || list-any f xs

  list-elem : {{_ : Eq A}} → A → List A → Bool
  list-elem x = list-any (x ==_)

  list-keepIf list-dropIf : (A → Bool) → List A → List A
  list-keepIf f [] = []
  list-keepIf f (x ∷ xs) = if f x then x ∷ list-keepIf f xs else list-keepIf f xs
  list-dropIf f = list-keepIf (λ x → not (f x))

  module _ {B : Set} where
    list-map : (A → B) → List A → List B
    list-map f [] = []
    list-map f (x ∷ xs) = f x ∷ list-map f xs

    list-concatMap : (A → List B) → List A → List B
    list-concatMap f [] = []
    list-concatMap f (x ∷ xs) = f x ++ list-concatMap f xs

    list-foldl : (B → A → B) → B → List A → B
    list-foldl f y [] = y
    list-foldl f y (x ∷ xs) = list-foldl f (f y x) xs

list-generate : {A : Set} → Int → (Int → A) → List A
list-generate {A} count f = from count 0
  where
  from : Int → Int → List A
  from zero n = []
  from (suc left) n = f n ∷ from left (suc n)
