module Fragment.PlaceLaws where

open import Equality
open import Fragment.Contexts
open import Fragment.Places

private variable
  r s : Int Γ

∩-swap : (r s : Int Γ) → r ∩ s ≡ s ∩ r
∩-swap r s = cong opposite (∪-swap (opposite r) (opposite s))

∩-regroup : (r s t : Int Γ) → (r ∩ s) ∩ t ≡ r ∩ (s ∩ t)
∩-regroup r s t = cong opposite (∪-regroup (opposite r) (opposite s) (opposite t))

∪-over-∩ : (r s t : Int Γ) → (r ∪ s) ∩ t ≡ (r ∩ t) ∪ (s ∩ t)
∪-over-∩ r s t = trans (∩-swap (r ∪ s) t) (trans (∩-over-∪ t r s)
  (trans (cong (_∪ (t ∩ s)) (∩-swap t r)) (cong ((r ∩ t) ∪_) (∩-swap t s))))

both : r ≡ finish → s ≡ finish → r ∩ s ≡ finish
both {s = s} f g = trans (cong (_∩ s) f) g

left : r ∩ s ≡ finish → r ≡ finish
left {r = r} {s} f = trans (sym (∪-absorbs r s)) (cong (r ∪_) f)

right : r ∩ s ≡ finish → s ≡ finish
right {r = r} {s} f = left {r = s} {r} (trans (∩-swap s r) f)

