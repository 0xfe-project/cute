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

-- The rest is used by the evaluator, conversion and the checker.
infix 4 _/=_ _>_ _<=_
_/=_ : {A : Set} {{_ : Eq A}} → A → A → Bool
x /= y = not (x == y)

_>_ _<=_ : Int → Int → Bool
m > n = n < m
m <= n = not (n < m)

min : Int → Int → Int
min m n = if m < n then m else n

infix 0 case_of_
case_of_ : {A B : Set} → A → (A → B) → B
case x of f = f x

data Unit : Set where
  unit : Unit

module _ {A : Set} where
  list-length : List A → Int
  list-length [] = 0
  list-length (x ∷ xs) = suc (list-length xs)

  list-null : List A → Bool
  list-null [] = True
  list-null (x ∷ xs) = False

  list-all : (A → Bool) → List A → Bool
  list-all f [] = True
  list-all f (x ∷ xs) = f x && list-all f xs

  list-find : (A → Bool) → List A → Maybe A
  list-find f [] = Nothing
  list-find f (x ∷ xs) = if f x then Just x else list-find f xs

  list-head : List A → Maybe A
  list-head [] = Nothing
  list-head (x ∷ xs) = Just x

  list-index : Int → List A → Maybe A
  list-index n [] = Nothing
  list-index zero (x ∷ xs) = Just x
  list-index (suc n) (x ∷ xs) = list-index n xs

  list-take list-drop : Int → List A → List A
  list-take zero xs = []
  list-take (suc n) [] = []
  list-take (suc n) (x ∷ xs) = x ∷ list-take n xs
  list-drop zero xs = xs
  list-drop (suc n) [] = []
  list-drop (suc n) (x ∷ xs) = list-drop n xs

  list-replicate : Int → A → List A
  list-replicate zero x = []
  list-replicate (suc n) x = x ∷ list-replicate n x

  list-reverse : List A → List A
  list-reverse xs = list-foldl (λ ys x → x ∷ ys) [] xs

  list-zip : {B : Set} → List A → List B → List (A × B)
  list-zip (x ∷ xs) (y ∷ ys) = (x , y) ∷ list-zip xs ys
  list-zip _ _ = []

  list-indexed : List A → List (Int × A)
  list-indexed xs = from 0 xs
    where
    from : Int → List A → List (Int × A)
    from n [] = []
    from n (x ∷ xs) = (n , x) ∷ from (suc n) xs

fromMaybe : {A : Set} → A → Maybe A → A
fromMaybe y m = maybe y (λ x → x) m

maybeMap : {A B : Set} → (A → B) → Maybe A → Maybe B
maybeMap f m = maybe Nothing (λ x → Just (f x)) m

-- Texts, which the kernel only compares
open import Agda.Builtin.String public using (String)
open import Agda.Builtin.String using (primStringToList)
open import Agda.Builtin.String.Properties using (primStringToListInjective)
open import Agda.Builtin.Char using (Char; primCharToNat)
open import Agda.Builtin.Char.Properties using (primCharToNatInjective)
import Agda.Builtin.List as Listed
import Agda.Builtin.Equality as Equal

equal-letters : Listed.List Char → Listed.List Char → Bool
equal-letters Listed.[] Listed.[] = True
equal-letters (c Listed.∷ s) (d Listed.∷ t) = (primCharToNat c == primCharToNat d) && equal-letters s t
equal-letters _ _ = False

instance
  eq-text : Eq String
  eq-text = record { _==_ = λ s t → equal-letters (primStringToList s) (primStringToList t) ; same = λ s t e → texts s t (lists (primStringToList s) (primStringToList t) e) }
    where
    data Same {A : Set} (x : A) : A → Prop where
      same-one : Same x x
    letter : (m n : Nat) → (m == n) ≡ True → m Equal.≡ n
    letter zero zero e = Equal.refl
    letter (suc m) (suc n) e = next (letter m n e)
      where
      next : {m n : Nat} → m Equal.≡ n → suc m Equal.≡ suc n
      next Equal.refl = Equal.refl
    both : {a b : Bool} → (a && b) ≡ True → a ≡ True
    both {True} e = refl
    rest : {a b : Bool} → (a && b) ≡ True → b ≡ True
    rest {True} e = e
    joined : {c d : Char} {s t : Listed.List Char} → c Equal.≡ d → s Equal.≡ t → (c Listed.∷ s) Equal.≡ (d Listed.∷ t)
    joined Equal.refl Equal.refl = Equal.refl
    lists : (s t : Listed.List Char) → equal-letters s t ≡ True → s Equal.≡ t
    lists Listed.[] Listed.[] e = Equal.refl
    lists (c Listed.∷ s) (d Listed.∷ t) e = joined (primCharToNatInjective c d (letter (primCharToNat c) (primCharToNat d) (both e)))
      (lists s t (rest {primCharToNat c == primCharToNat d} e))
    texts : (s t : String) → primStringToList s Equal.≡ primStringToList t → s ≡ t
    texts s t e = plain (primStringToListInjective s t e)
      where
      plain : {s t : String} → s Equal.≡ t → s ≡ t
      plain Equal.refl = refl

text-same : (s : String) → (s == s) ≡ True
text-same s = all (primStringToList s)
  where
  number : (n : Nat) → (n == n) ≡ True
  number zero = refl
  number (suc n) = number n
  first : {a b : Bool} → a ≡ True → b ≡ True → (a && b) ≡ True
  first refl e = e
  all : (s : Listed.List Char) → equal-letters s s ≡ True
  all Listed.[] = refl
  all (c Listed.∷ s) = first (number (primCharToNat c)) (all s)

-- A map from names or numbers, as the list of what was put into it. What was put in last comes first.
OrdMap : Set → Set → Set
OrdMap A B = List (A × B)

map-empty : {A B : Set} → OrdMap A B
map-empty = []

map-toList : {A B : Set} → OrdMap A B → List (A × B)
map-toList m = m

module _ {A B : Set} {{_ : Eq A}} where
  map-lookup : A → OrdMap A B → Maybe B
  map-lookup x [] = Nothing
  map-lookup x ((y , b) ∷ m) = if y == x then Just b else map-lookup x m

  map-member : A → OrdMap A B → Bool
  map-member x m = maybe False (λ _ → True) (map-lookup x m)

  map-insert : A → B → OrdMap A B → OrdMap A B
  map-insert x b m = (x , b) ∷ m

-- How much a program may still do. Each call in a circle of functions that may run forever uses up one step.
data Fuel : Set where
  none : Fuel
  more : Fuel → Fuel

-- What a program comes to: a result, a refusal, or nothing, because it aborted or ran out of fuel
data Run (A : Set) : Set where
  done : A → Run A
  refused stuck : Run A

infixl 1 _>>=_ _>>_
_>>=_ : {A B : Set} → Run A → (A → Run B) → Run B
done x >>= f = f x
refused >>= f = refused
stuck >>= f = stuck

_>>_ : {A B : Set} → Run A → Run B → Run B
m >> n = m >>= λ _ → n

accepted : {A : Set} → Run A → Bool
accepted (done x) = True
accepted _ = False

require : Bool → Run Unit
require True = done unit
require False = refused

module _ {A : Set} where
  each : (A → Run Unit) → List A → Run Unit
  each f [] = done unit
  each f (x ∷ xs) = f x >> each f xs

  list-any! list-all! : (A → Run Bool) → List A → Run Bool
  list-any! f [] = done False
  list-any! f (x ∷ xs) = f x >>= λ b → if b then done True else list-any! f xs
  list-all! f [] = done True
  list-all! f (x ∷ xs) = f x >>= λ b → if b then list-all! f xs else done False

  list-keepIf! : (A → Run Bool) → List A → Run (List A)
  list-keepIf! f [] = done []
  list-keepIf! f (x ∷ xs) = f x >>= λ b → list-keepIf! f xs >>= λ ys → done (if b then x ∷ ys else ys)

  module _ {B : Set} where
    list-map! : (A → Run B) → List A → Run (List B)
    list-map! f [] = done []
    list-map! f (x ∷ xs) = f x >>= λ y → list-map! f xs >>= λ ys → done (y ∷ ys)

    list-concatMap! : (A → Run (List B)) → List A → Run (List B)
    list-concatMap! f [] = done []
    list-concatMap! f (x ∷ xs) = f x >>= λ ys → list-concatMap! f xs >>= λ zs → done (ys ++ zs)

    list-foldl! : (B → A → Run B) → B → List A → Run B
    list-foldl! f y [] = done y
    list-foldl! f y (x ∷ xs) = f y x >>= λ z → list-foldl! f z xs

list-generate! : {A : Set} → Int → (Int → Run A) → Run (List A)
list-generate! {A} count f = from count 0
  where
  from : Int → Int → Run (List A)
  from zero n = done []
  from (suc left) n = f n >>= λ x → from left (suc n) >>= λ xs → done (x ∷ xs)
