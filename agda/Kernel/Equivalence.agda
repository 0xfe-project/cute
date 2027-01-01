module Kernel.Equivalence where

open import Equality using (_≡_; refl; cong)
open import Kernel.Heff
open import Kernel.Syntax

-- Translated from src/cute/kernel/equivalence.hf by Kernel/translate.py. Do not edit it here.

lam : String → Term → Term
lam x = Lam (explicit x)

app : Term → Term → Term
app = App Explicit

path : Term → Term → Term → Term
path = PathP "_"

fiberOf : Int → Int → Int → Int → Term
fiberOf t a f y = Sigma (explicit "x") (Var t) (path (Var (a + 2)) (app (Var (f + 1)) (Var 0)) (Var (y + 1)))

fiberType : Term
fiberType = lam "T" (lam "A" (lam "f" (lam "y" (fiberOf 3 2 1 0))))

provenOf : Term
provenOf = Pi (explicit "y") (Var 1) (Sigma (explicit "center") (fiberOf 3 2 1 0) (Pi (explicit "z") (fiberOf 4 3 2 1) (path (fiberOf 6 5 4 3) (Var 1) (Var 0))))

equivalenceType : Term
equivalenceType = lam "T" (lam "A" (Sigma (explicit "f") (Pi (explicit "_") (Var 1) (Var 1)) provenOf))

provenType : Term
provenType = lam "T" (lam "A" (lam "f" provenOf))

identityEquivalence : Term
identityEquivalence = lam "A" (Tuple (lam "x" (Var 0)) (lam "y" (Tuple (Tuple (Var 0) (PLam "_" (Var 1))) (lam "z" (PLam "i" (Tuple (PApp (Snd (Var 1)) (Fst (Var 1)) (Var 2) (DimNegate (Var 0))) (PLam "j" (PApp (Snd (Var 2)) (Fst (Var 2)) (Var 3) (DimJoin (DimNegate (Var 1)) (Var 0))))))))))
