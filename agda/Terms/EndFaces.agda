module Terms.EndFaces where

open import Equality
open import Syntax.Contexts
open import Syntax.Places

-- The faces used for paths are kept as operations of their own, with one rule each. Agda tries every rule of an operation
-- on places separately and works out the places again each time, which takes very long for faces inside faces.
opaque
  -- Where k is at an end
  at-ends : Int Γ → Int Γ
  at-ends k = opposite k ∪ k

  at-ends-is : (k : Int Γ) → at-ends k ≡ opposite k ∪ k
  at-ends-is k = refl

  at-ends[] : {k : Int Γ} {σ : Sub Δ Γ} → at-ends k [ σ ]I ≡ at-ends (k [ σ ]I)
  at-ends[] = refl

  at-ends-start : at-ends (start {Γ}) ≡ finish
  at-ends-start = refl

  at-ends-finish : at-ends (finish {Γ}) ≡ finish
  at-ends-finish = refl
{-# REWRITE at-ends[] #-}

opaque
  -- Where r is reached or k is at an end
  or-ends : Int Γ → Int Γ → Int Γ
  or-ends r k = r ∪ at-ends k

  or-ends-is : (r k : Int Γ) → or-ends r k ≡ r ∪ at-ends k
  or-ends-is r k = refl

  or-ends[] : {r k : Int Γ} {σ : Sub Δ Γ} → or-ends r k [ σ ]I ≡ or-ends (r [ σ ]I) (k [ σ ]I)
  or-ends[] = refl

  or-reached : {r : Int Γ} (k : Int Γ) → r ≡ finish → or-ends r k ≡ finish
  or-reached k refl = refl

  or-at-end : (r : Int Γ) {k : Int Γ} → at-ends k ≡ finish → or-ends r k ≡ finish
  or-at-end r e = cong (r ∪_) e
{-# REWRITE or-ends[] #-}

-- The two parts of these faces cover everything where the faces are reached.
ends-cover : {k : Int Γ} → at-ends k ≡ finish → opposite k ∪ k ≡ finish
ends-cover {k = k} h = trans (sym (at-ends-is k)) h

or-cover : {r k : Int Γ} → or-ends r k ≡ finish → r ∪ at-ends k ≡ finish
or-cover {r = r} {k} h = trans (sym (or-ends-is r k)) h

opaque
  -- The place seen from the other end
  turned : Int Γ → Int Γ
  turned k = opposite k

  turned-is : (k : Int Γ) → turned k ≡ opposite k
  turned-is k = refl

  turned[] : {k : Int Γ} {σ : Sub Δ Γ} → turned k [ σ ]I ≡ turned (k [ σ ]I)
  turned[] = refl

  turned-start : turned (start {Γ}) ≡ finish
  turned-start = refl

  turned-finish : turned (finish {Γ}) ≡ start
  turned-finish = refl
{-# REWRITE turned[] turned-start turned-finish #-}
