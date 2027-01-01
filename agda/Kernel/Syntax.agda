module Kernel.Syntax where

open import Equality using (_≡_; refl; cong)
open import Kernel.Heff
open import Kernel.Level

-- Translated from src/cute/kernel/syntax.hf by Kernel/translate.py. Do not edit it here.

data Icit : Set where
  Explicit : Icit
  Implicit : Icit

instance
  eq-Icit : Eq Icit
  eq-Icit = record { _==_ = equal ; same = equal-same }
    where
    equal : Icit → Icit → Bool
    equal Explicit Explicit = True
    equal Implicit Implicit = True
    equal _ _ = False
    equal-same : (x y : Icit) → equal x y ≡ True → x ≡ y
    equal-same Explicit Explicit e = refl
    equal-same Implicit Implicit e = refl

record Binder : Set where
  field
    name : String
    icit : Icit

data Term : Set where
  Var : Int → Term
  Const : String → (List Level) → Term
  Meta : Int → Term
  Univ : Level → Term
  Pi : Binder → Term → Term → Term
  Lam : Binder → Term → Term
  App : Icit → Term → Term → Term
  Sigma : Binder → Term → Term → Term
  Tuple : Term → Term → Term
  Fst : Term → Term
  Snd : Term → Term
  PathP : String → Term → Term → Term → Term
  PLam : String → Term → Term
  PApp : Term → Term → Term → Term → Term
  DimZero : Term
  DimOne : Term
  DimMeet : Term → Term → Term
  DimJoin : Term → Term → Term
  DimNegate : Term → Term
  Transp : String → Term → Term → Term → Term
  HComp : String → Term → (List (Term × Term)) → Term → Term
  Glue : Level → Term → (List (Term × Term)) → Term
  GlueElement : Term → (List (Term × Term)) → Term → Term
  Unglue : Term → Term → Term
  Data : String → (List Level) → (List Term) → Term
  Con : String → (List Level) → String → (List Term) → (List Term) → (List Term) → Term
  Elim : String → (List Level) → (List Term) → (List String) → Term → (List (String × (List String) × Term)) → Term → Term
  Numeral : String → Int → Term
  Let : Binder → Term → Term → Term → Term

data Primitive : Set where
  Adds : Primitive
  Multiplies : Primitive
  Subtracts : Primitive
  Divides : Primitive
  Remains : Primitive
  Compares : Primitive
  Matches : Primitive

instance
  eq-Primitive : Eq Primitive
  eq-Primitive = record { _==_ = equal ; same = equal-same }
    where
    equal : Primitive → Primitive → Bool
    equal Adds Adds = True
    equal Multiplies Multiplies = True
    equal Subtracts Subtracts = True
    equal Divides Divides = True
    equal Remains Remains = True
    equal Compares Compares = True
    equal Matches Matches = True
    equal _ _ = False
    equal-same : (x y : Primitive) → equal x y ≡ True → x ≡ y
    equal-same Adds Adds e = refl
    equal-same Multiplies Multiplies e = refl
    equal-same Subtracts Subtracts e = refl
    equal-same Divides Divides e = refl
    equal-same Remains Remains e = refl
    equal-same Compares Compares e = refl
    equal-same Matches Matches e = refl

data Shape : Set where
  NonRecursive : Shape
  Recursive : Shape
  RecursivePi : Shape → Shape
  RecursivePath : Shape → Shape

instance
  eq-Shape : Eq Shape
  eq-Shape = record { _==_ = equal ; same = equal-same }
    where
    equal : Shape → Shape → Bool
    equal NonRecursive NonRecursive = True
    equal Recursive Recursive = True
    equal (RecursivePi x0) (RecursivePi y0) = equal x0 y0
    equal (RecursivePath x0) (RecursivePath y0) = equal x0 y0
    equal _ _ = False
    equal-same : (x y : Shape) → equal x y ≡ True → x ≡ y
    equal-same NonRecursive NonRecursive e = refl
    equal-same Recursive Recursive e = refl
    equal-same (RecursivePi x0) (RecursivePi y0) e = cong RecursivePi (equal-same x0 y0 e)
    equal-same (RecursivePath x0) (RecursivePath y0) e = cong RecursivePath (equal-same x0 y0 e)

record Argument : Set where
  field
    binder : Binder
    shape : Shape
    dependent : Bool
    typ : Term

record Constructor : Set where
  field
    name : String
    arguments : List Argument
    dimensions : List String
    boundary : List (Term × Term)

record Inductive : Set where
  field
    name : String
    parameters : List (Binder × Term)
    levels : Int
    level : Level
    higher : Bool
    indices : Int
    constructors : List Constructor

data Declaration : Set where
  Definition : String → Int → Term → Term → Declaration
  Postulate : String → Int → Term → Declaration
  Declared : Inductive → Declaration
  Accelerated : String → Primitive → Declaration

record Occurrences : Set where
  field
    variable-at : Int → Int → Bool
    name : String → (List Level) → Bool
    numeral : String → Bool
    eliminated : String → Bool
    level : Level → Bool
    unsolved : Bool

explicit : String → Binder
explicit x = record { name = x ; icit = Explicit }

declarationName : Declaration → String
declarationName (Definition x _ _ _) = x
declarationName (Postulate x _ _) = x
declarationName (Declared d) = Inductive.name d
declarationName (Accelerated x _) = x

isNumeric : Inductive → Bool
isNumeric d = (list-null (Inductive.parameters d) && (case Inductive.constructors d of λ where
    (z ∷ s ∷ []) → (list-null (Constructor.arguments z) && (list-null (Constructor.dimensions z) && (list-null (Constructor.dimensions s) && ((list-map (λ a → Argument.shape a) (Constructor.arguments s)) == (Recursive ∷ [])))))
    _ → False))

arity : Primitive → Int
arity Divides = 4
arity Remains = 4
arity _ = 2

constructorOf : String → Inductive → Maybe Constructor
constructorOf c d = list-find (λ k → ((Constructor.name k) == c)) (Inductive.constructors d)

hasConstructor : Inductive → String → Bool
hasConstructor d c = maybe False (λ _ → True) (constructorOf c d)

occurs : Fuel → Occurrences → Int → Term → Run Bool
occurs-here : Fuel → Occurrences → Int → Term → Run Bool
occurs-under : Fuel → Occurrences → Int → Int → Term → Run Bool
occurs-each : Fuel → Occurrences → Int → (List Term) → Run Bool
occurs-system : Fuel → Occurrences → Int → Int → (List (Term × Term)) → Run Bool

occurs none _ _ _ = stuck
occurs (more fuel) o k (Var i) = done (Occurrences.variable-at o k i)
occurs (more fuel) o k (Const x s) = done (Occurrences.name o x s || list-any (Occurrences.level o) s)
occurs (more fuel) o k (Meta _) = done (Occurrences.unsolved o)
occurs (more fuel) o k (Univ l) = done (Occurrences.level o l)
occurs (more fuel) o k (Numeral x _) = done (Occurrences.numeral o x)
occurs (more fuel) o k (Pi _ a b) = do
    v1 ← occurs-here fuel o k a
    if v1 then done True else (occurs-under fuel o k 1 b)
occurs (more fuel) o k (Lam _ b) = occurs-under fuel o k 1 b
occurs (more fuel) o k (App _ f a) = do
    v2 ← occurs-here fuel o k f
    if v2 then done True else (occurs-here fuel o k a)
occurs (more fuel) o k (Sigma _ a b) = do
    v3 ← occurs-here fuel o k a
    if v3 then done True else (occurs-under fuel o k 1 b)
occurs (more fuel) o k (Tuple a b) = do
    v4 ← occurs-here fuel o k a
    if v4 then done True else (occurs-here fuel o k b)
occurs (more fuel) o k (Fst a) = occurs-here fuel o k a
occurs (more fuel) o k (Snd a) = occurs-here fuel o k a
occurs (more fuel) o k (PathP _ a x y) = do
    v5 ← occurs-under fuel o k 1 a
    if v5 then done True else (do
      v6 ← occurs-here fuel o k x
      if v6 then done True else (occurs-here fuel o k y))
occurs (more fuel) o k (PLam _ b) = occurs-under fuel o k 1 b
occurs (more fuel) o k (PApp p x y r) = do
    v7 ← occurs-here fuel o k p
    if v7 then done True else (do
      v8 ← occurs-here fuel o k x
      if v8 then done True else (do
        v9 ← occurs-here fuel o k y
        if v9 then done True else (occurs-here fuel o k r)))
occurs (more fuel) o k DimZero = done False
occurs (more fuel) o k DimOne = done False
occurs (more fuel) o k (DimMeet r s) = do
    v10 ← occurs-here fuel o k r
    if v10 then done True else (occurs-here fuel o k s)
occurs (more fuel) o k (DimJoin r s) = do
    v11 ← occurs-here fuel o k r
    if v11 then done True else (occurs-here fuel o k s)
occurs (more fuel) o k (DimNegate r) = occurs-here fuel o k r
occurs (more fuel) o k (Transp _ a r x) = do
    v12 ← occurs-under fuel o k 1 a
    if v12 then done True else (do
      v13 ← occurs-here fuel o k r
      if v13 then done True else (occurs-here fuel o k x))
occurs (more fuel) o k (HComp _ a bs x) = do
    v14 ← occurs-here fuel o k a
    if v14 then done True else (do
      v15 ← occurs-system fuel o k 1 bs
      if v15 then done True else (occurs-here fuel o k x))
occurs (more fuel) o k (Glue l a bs) = if Occurrences.level o l then done True else (do
    v16 ← occurs-here fuel o k a
    if v16 then done True else (occurs-system fuel o k 0 bs))
occurs (more fuel) o k (GlueElement a bs x) = do
    v17 ← occurs-here fuel o k a
    if v17 then done True else (do
      v18 ← occurs-system fuel o k 0 bs
      if v18 then done True else (occurs-here fuel o k x))
occurs (more fuel) o k (Unglue a x) = do
    v19 ← occurs-here fuel o k a
    if v19 then done True else (occurs-here fuel o k x)
occurs (more fuel) o k (Data x s ps) = if Occurrences.name o x s then done True else (if list-any (Occurrences.level o) s then done True else (occurs-each fuel o k ps))
occurs (more fuel) o k (Con x s _ ps args dims) = if Occurrences.name o x s then done True else (if list-any (Occurrences.level o) s then done True else (do
    v20 ← occurs-each fuel o k ps
    if v20 then done True else (do
      v21 ← occurs-each fuel o k args
      if v21 then done True else (occurs-each fuel o k dims))))
occurs (more fuel) o k (Elim x s ps xs m bs v) = if Occurrences.eliminated o x then done True else (if list-any (Occurrences.level o) s then done True else (do
    v22 ← occurs-each fuel o k ps
    if v22 then done True else (do
      v23 ← occurs-under fuel o k (list-length xs) m
      if v23 then done True else (do
        v24 ← list-any! (λ (_ , ys , b) → occurs-under fuel o k (list-length ys) b) bs
        if v24 then done True else (occurs-here fuel o k v)))))
occurs (more fuel) o k (Let _ a x b) = do
    v25 ← occurs-here fuel o k a
    if v25 then done True else (do
      v26 ← occurs-here fuel o k x
      if v26 then done True else (occurs-under fuel o k 1 b))

occurs-here none _ _ _ = stuck
occurs-here (more fuel) o k u = occurs fuel o k u

occurs-under none _ _ _ _ = stuck
occurs-under (more fuel) o k n u = occurs fuel o (k + n) u

occurs-each none _ _ _ = stuck
occurs-each (more fuel) o k us = list-any! (occurs-here fuel o k) us

occurs-system none _ _ _ _ = stuck
occurs-system (more fuel) o k n bs = list-any! (λ (r , u) → do
      v1 ← occurs-here fuel o k r
      if v1 then done True else (occurs-under fuel o k n u)) bs

nothing : Occurrences
nothing = record { variable-at = (λ _ _ → False) ; name = (λ _ _ → False) ; numeral = (λ _ → False) ; eliminated = (λ _ → False) ; level = (λ _ → False) ; unsolved = False }

mentionsName : Fuel → String → Term → Run Bool
mentionsName fuel x = occurs fuel (record nothing { name = (λ y _ → (y == x)) ; numeral = (λ y → (y == x)) ; eliminated = (λ y → (y == x)) }) 0

eliminatesOrInstantiates : Fuel → Inductive → Term → Run Bool
eliminatesOrInstantiates fuel d = occurs fuel (record nothing { name = (λ y ls → ((y == (Inductive.name d)) && (ls /= (identity (Inductive.levels d))))) ; numeral = (λ y → (y == (Inductive.name d))) ; eliminated = (λ y → (y == (Inductive.name d))) }) 0

mentionsBelow : Fuel → Int → Term → Run Bool
mentionsBelow fuel n = occurs fuel (record nothing { variable-at = (λ k i → ((i >= k) && (i < (k + n)))) }) 0
