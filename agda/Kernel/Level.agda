module Kernel.Level where

open import Equality using (_≡_; cong; trans)
open import Kernel.Heff

-- Translated from src/cute/kernel/level.hf by Kernel/translate.py. Do not edit it here.

data Level : Set where
  MkLevel : Int → (List (Int × Int)) → Level

instance
  eq-Level : Eq Level
  eq-Level = record { _==_ = equal ; same = equal-same }
    where
    equal : Level → Level → Bool
    equal (MkLevel x0 x1) (MkLevel y0 y1) = (x0 == y0) && (x1 == y1)
    equal-same : (x y : Level) → equal x y ≡ True → x ≡ y
    equal-same (MkLevel x0 x1) (MkLevel y0 y1) e = and-both {x0 == y0} e λ e0 e1 → trans (cong (λ z → MkLevel z x1) (same x0 y0 e0)) (cong (λ z → MkLevel y0 z) (same x1 y1 e1))

normal : Int → List (Int × Int) → Level
normal least offsets =
  MkLevel
    (if list-any (λ (_ , k) → k >= least) offsets then 0 else least)
    offsets

fixed : Int → Level
fixed n = MkLevel n []

level-variable : Int → Level
level-variable v = MkLevel 0 ((v , 0) ∷ [])

raised : Int → Level → Level
raised by (MkLevel least offsets) = normal (least + by) (list-map (λ (v , k) → (v , k + by)) offsets)

highest : Level → Level → Level
highest (MkLevel m vs) (MkLevel n ws) = normal (max m n) (merged vs ws)
  module highest-parts where
  merged : List (Int × Int) → List (Int × Int) → List (Int × Int)
  merged [] ys = ys
  merged xs [] = xs
  merged ((v , j) ∷ xs) ((w , k) ∷ ys) =
    if v == w then (v , max j k) ∷ merged xs ys
    else if v < w then (v , j) ∷ merged xs ((w , k) ∷ ys)
    else (w , k) ∷ merged ((v , j) ∷ xs) ys

fitsIn : Level → Level → Bool
fitsIn small large = highest small large == large

instantiated : (Int → Level) → Level → Level
instantiated f (MkLevel least offsets) =
  list-foldl
    (λ l (v , k) → highest l (raised k (f v)))
    (fixed least)
    offsets

identity : Int → List Level
identity count = list-generate count level-variable

variablesIn offsetsIn : Level → List Int
variablesIn (MkLevel _ offsets) = list-map fst offsets
offsetsIn (MkLevel _ offsets) = list-map snd offsets

leastOf : Level → Int
leastOf (MkLevel least _) = least
