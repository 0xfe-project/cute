module Syntax.Always where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces

-- The part of a face that is reached at every point of a line
postulate
  always : Int (Γ ▷I) → Int Γ
  always[] : {r : Int (Γ ▷I)} {σ : Sub Δ Γ} → always r [ σ ]I ≡ always (r [ σ ↑I ]I)
  always-start : always (start {Γ ▷I}) ≡ start
  always-finish : always (finish {Γ ▷I}) ≡ finish
  always-same : {r : Int Γ} → always (r [ pI ]I) ≡ r
  always-opposite-same : {r : Int Γ} → always (opposite (r [ pI ]I)) ≡ opposite r
  always-∪ : {r s : Int (Γ ▷I)} → always (r ∪ s) ≡ always r ∪ always s
  always-∩ : {r s : Int (Γ ▷I)} → always (r ∩ s) ≡ always r ∩ always s
  always-line : always (qI {Γ}) ≡ start
  always-opposite-line : always (opposite (qI {Γ})) ≡ start
{-# REWRITE always[] always-start always-finish always-same always-opposite-same always-∪ always-∩ always-line always-opposite-line #-}

postulate
  everywhere : (r : Int (Γ ▷I)) → r [ pF {r = always r} ↑I ]I ≡ finish

-- The face is reached at every point of the line, and so at each of them.
everywhere-at : (r : Int (Γ ▷I)) (σ : Sub Δ Γ) (f : always r [ σ ]I ≡ finish) (k : Int Δ) → r [ σ ,I k ]I ≡ finish
everywhere-at r σ f k = cong (_[ (_,F_ {r = always r} σ f) ,I k ]I) (everywhere r)

-- A face that is reached on the whole line is always reached.
always-reached : {r : Int (Γ ▷I)} → r ≡ finish → always r ≡ finish
always-reached e = cong always e
