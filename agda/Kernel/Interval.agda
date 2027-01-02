module Kernel.Interval where

open import Equality using (_≡_; cong; trans)
open import Kernel.Heff

-- Translated from src/cute/kernel/interval.hf by Kernel/translate.py. Do not edit it here.

Literal : Set
Literal = Int

Face : Set
Face = List Literal

data Interval : Set where
  Join : (List Face) → Interval

zero : Interval
zero = Join []

one : Interval
one = Join ([] ∷ [])

dimension : Int → Interval
dimension level = Join ((2 * level + 1 ∷ []) ∷ [])

opposite : Literal → Literal
opposite l = if l % 2 == 0 then l + 1 else l - 1

levelOf : Literal → Int
levelOf l = l / 2

compareFaces : Face → Face → Ordering
compareFaces [] [] = EQ
compareFaces [] _ = LT
compareFaces _ [] = GT
compareFaces (a ∷ xs) (b ∷ ys) = case compare a b
  less LT
  equal compareFaces xs ys
  greater GT

mergeFaces : Face → Face → Face
mergeFaces [] g = g
mergeFaces f [] = f
mergeFaces (a ∷ xs) (b ∷ ys) = case compare a b
  less a ∷ mergeFaces xs (b ∷ ys)
  equal a ∷ mergeFaces xs ys
  greater b ∷ mergeFaces (a ∷ xs) ys

entails : Face → Face → Bool
entails _ [] = True
entails [] _ = False
entails (a ∷ xs) (b ∷ ys) = case compare a b
  less entails xs (b ∷ ys)
  equal entails xs ys
  greater False

insertFace : Face → List Face → List Face
insertFace f [] = (f ∷ [])
insertFace f (g ∷ gs) = case compareFaces f g
  less f ∷ g ∷ gs
  equal g ∷ gs
  greater g ∷ insertFace f gs

addFace : List Face → Face → List Face
addFace fs f =
  if list-any (λ (g : Face) → entails f g) fs
  then fs
  else insertFace f (list-keepIf (λ (g : Face) → not (entails g f)) fs)

fromFaces : List Face → Interval
fromFaces fs = Join (list-foldl addFace [] fs)

join : Interval → Interval → Interval
join (Join xs) (Join ys) = Join (list-foldl addFace xs ys)

meet : Interval → Interval → Interval
meet (Join xs) (Join ys) = fromFaces (list-concatMap (λ (a : Face) → list-map (mergeFaces a) ys) xs)

negateFace : Face → Interval
negateFace f = fromFaces (list-map (λ (l : Literal) → (opposite l ∷ [])) f)

negate : Interval → Interval
negate (Join fs) = list-foldl (λ acc f → meet acc (negateFace f)) one fs

isOne : Interval → Bool
isOne (Join ([] ∷ [])) = True
isOne _ = False

isZero : Interval → Bool
isZero (Join []) = True
isZero _ = False

sameInterval : Interval → Interval → Bool
sameInterval (Join xs) (Join ys) = xs == ys

contradicts : Face → Literal → Bool
contradicts f l = list-elem (opposite l) f

consistent : Face → Bool
consistent f = not (list-any (contradicts f) f)

restrictFace : Face → Face → Maybe Face
restrictFace known f =
  if list-any (contradicts known) f
  then Nothing
  else Just (list-dropIf (λ (l : Literal) → list-elem l known) f)

restrict : Face → Interval → Interval
restrict [] r = r
restrict known (Join fs) = fromFaces (list-concatMap kept fs)
  module restrict-parts where
  kept : Face → List Face
  kept f = maybe [] (λ g → (g ∷ [])) (restrictFace known f)

solutions : Interval → List Face
solutions (Join fs) = list-keepIf consistent fs

facesOf : Interval → List Face
facesOf (Join fs) = fs

mentions : Int → Face → Bool
mentions level = list-any (λ (l : Literal) → levelOf l == level)

faceInterval : Face → Interval
faceInterval f = Join (f ∷ [])

Substitution : Set
Substitution = List (Int × Interval)

imageOf : Substitution → Literal → Interval
imageOf [] l = Join ((l ∷ []) ∷ [])
imageOf ((k , r) ∷ rest) l =
  if k == levelOf l
  then if l % 2 == 1 then r else negate r
  else imageOf rest l

substitute : Substitution → Interval → Interval
substitute [] r = r
substitute s (Join fs) = list-foldl (λ acc f → join acc (image f)) zero fs
  module substitute-parts where
  image : Face → Interval
  image f = list-foldl (λ acc l → meet acc (imageOf s l)) one f

andThen : Substitution → Substitution → Substitution
andThen [] t = t
andThen s [] = s
andThen s t = list-map (λ (k , r) → (k , substitute t r)) s ++ t
