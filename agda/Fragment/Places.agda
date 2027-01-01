module Fragment.Places where

open import Equality
open import Fragment.Contexts

-- Places have the operations of the interval. A face is where a place is at the finish.
infixl 6 _∪_
infixl 7 _∩_
postulate
  opposite : Int Γ → Int Γ
  _∪_ _∩_ : Int Γ → Int Γ → Int Γ

private variable
  r s : Int Γ

postulate
  opposite[] : {r : Int Γ} {σ : Sub Δ Γ} → opposite r [ σ ]I ≡ opposite (r [ σ ]I)
  ∪[] : {r s : Int Γ} {σ : Sub Δ Γ} → (r ∪ s) [ σ ]I ≡ r [ σ ]I ∪ s [ σ ]I
  ∩[] : {r s : Int Γ} {σ : Sub Δ Γ} → (r ∩ s) [ σ ]I ≡ r [ σ ]I ∩ s [ σ ]I
  opposite-start : opposite (start {Γ}) ≡ finish
  opposite-finish : opposite (finish {Γ}) ≡ start
  opposite-opposite : opposite (opposite r) ≡ r
  opposite-∪ : opposite (r ∪ s) ≡ opposite r ∩ opposite s
  opposite-∩ : opposite (r ∩ s) ≡ opposite r ∪ opposite s
  start-∪ : start ∪ r ≡ r
  ∪-start : r ∪ start ≡ r
  finish-∪ : finish ∪ r ≡ finish
  ∪-finish : r ∪ finish ≡ finish
  start-∩ : start ∩ r ≡ start
  ∩-start : r ∩ start ≡ start
  finish-∩ : finish ∩ r ≡ r
  ∩-finish : r ∩ finish ≡ r
{-# REWRITE opposite[] ∪[] ∩[] opposite-start opposite-finish opposite-opposite opposite-∪ opposite-∩ #-}
{-# REWRITE start-∪ ∪-start finish-∪ ∪-finish start-∩ ∩-start finish-∩ ∩-finish #-}
postulate
  ∪-swap : (r s : Int Γ) → r ∪ s ≡ s ∪ r
  ∪-regroup : (r s t : Int Γ) → (r ∪ s) ∪ t ≡ r ∪ (s ∪ t)
  ∪-absorbs : (r s : Int Γ) → r ∪ (r ∩ s) ≡ r
  ∩-over-∪ : (r s t : Int Γ) → r ∩ (s ∪ t) ≡ (r ∩ s) ∪ (r ∩ t)
