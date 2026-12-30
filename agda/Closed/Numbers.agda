module Closed.Numbers where

open import Equality
open import Syntax
open import Model.Sorts using (Σω; fst; snd; _,_; fstω)
open import Closed.Base
open import Closed.Contexts
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Model.Numbers sorts substitutions contexts

-- The closed numbers that are equal to a numeral
data Number : Tm ◇ ℕ → Set where
  ze-number : Number (ze refl)
  su-number : {n : Tm ◇ ℕ} → Number n → Number (su n refl)

-- The motive is only asked about closed numbers, so that it does not change when the context does.
recursion : {P : Ty (◇ ▷ ℕ) i} (Pᴹ : ∀ n → Number n → Tm ◇ (P [ id , n [ refl ] ]T) → Set (lev i))
  {z : Tm ◇ (P [ id , ze refl [ refl ] ]T)} {s : Tm (◇ ▷ ℕ ▷ P) (P [ next ]T)} →
  Pᴹ (ze refl) ze-number z →
  (∀ n (nᴹ : Number n) m → Pᴹ n nᴹ m → Pᴹ (su n refl) (su-number nᴹ) (s [ id , n [ refl ] , m [ refl ] ] refl)) →
  ∀ {n} (nᴹ : Number n) → Pᴹ n nᴹ (rec P z s n refl)
recursion Pᴹ zᴹ sᴹ ze-number = zᴹ
recursion Pᴹ zᴹ sᴹ (su-number nᴹ) = sᴹ _ nᴹ _ (recursion Pᴹ zᴹ sᴹ nᴹ)

numbers : Numbers
numbers = record
  { ℕᴹ = ty λ _ _ → Number
  ; zeᴹ = λ e → tm λ γ γᴹ → cast e γ γᴹ (ze refl) ze-number
  ; suᴹ = λ {n = n} nᴹ e → tm λ γ γᴹ → cast e γ γᴹ (su (n [ γ ] refl) refl) (su-number (value nᴹ γ γᴹ))
  ; ℕ[]ᴹ = refl
  ; ze[]ᴹ = λ { refl refl e'' → refl }
  ; su[]ᴹ = λ { refl refl f e'' → refl }
  ; recᴹ = λ {A = P} {z = z} {t = s} {n = n} Pᴹ h a b c zᴹ sᴹ nᴹ d → tm λ γ γᴹ →
      cast d γ γᴹ (rec (P [ γ ↑ ]T) (z [ γ ] refl) (s [ γ ↑ ↑ ] refl) (n [ γ ] refl) refl)
        (recursion (λ n nᴹ → of Pᴹ (γ , n [ refl ]) (γᴹ , nᴹ)) (value zᴹ γ γᴹ) (λ n nᴹ m mᴹ → value sᴹ (γ , n [ refl ] , m [ refl ]) ((γᴹ , nᴹ) , mᴹ)) (value nᴹ γ γᴹ))
  ; reczeᴹ = λ { h a b c e refl d' → refl }
  ; recsuᴹ = λ { h a b c e refl d' → refl }
  ; rec[]ᴹ = λ { h a b c refl refl a' k m h' b' c' v l w d' → refl }
  }
