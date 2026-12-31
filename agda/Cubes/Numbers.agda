module Cubes.Numbers where

open import Equality
open import Syntax.Contexts
open import Syntax.Numbers
open import Model.Sorts using (Σω; fst; snd; _,_; fstω)
open import Cubes.Base
open import Cubes.Contexts
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Cubes.Recursion
open import Model.Numbers sorts substitutions contexts

ℕᶜ : {Γᴹ : Conᴹ Γ} → Tyᴹ Γᴹ zero ℕ
ℕᶜ = ty (λ Ψ _ _ → Number Ψ) (λ _ _ _ _ n → number-shift n) (λ _ _ _ _ n → number-id n) (λ _ _ _ _ n → number-∘ n)

ze-term : {Γᴹ : Conᴹ Γ} → Tmᴹ Γᴹ ℕᶜ (ze refl)
ze-term = tm (λ _ _ _ → ze-number) (λ _ _ _ _ _ → refl)

su-term : {Γᴹ : Conᴹ Γ} {n : Tm Γ ℕ} → Tmᴹ Γᴹ ℕᶜ n → Tmᴹ Γᴹ ℕᶜ (su n refl)
su-term nᴹ = tm (λ Ψ γ x → su-number (value nᴹ Ψ γ x)) (λ Ψ γ x Φ ρ → cong su-number (value-shift nᴹ Ψ γ x Φ ρ))

good-number : {Γᴹ : Conᴹ Γ} {n : Tm Γ ℕ} → Tmᴹ Γᴹ ℕᶜ n → ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) → Good (Numbers-over Ψ) (n [ γ ] refl)
val (good-number nᴹ {Ψ} {γ} x) Φ ρ = value nᴹ Φ (γ ∘ ρ) (x ∣ ρ)
val-shift (good-number nᴹ {Ψ} {γ} x) Φ ρ = value-shift nᴹ Φ (γ ∘ ρ) (x ∣ ρ)

next-number : {Γᴹ : Conᴹ Γ} {P : Ty (Γ ▷ ℕ) i} {Pᴹ : Tyᴹ (Γᴹ ▷ᴹ ℕᶜ) i P} → Subᴹ (Γᴹ ▷ᴹ ℕᶜ ▷ᴹ Pᴹ) (Γᴹ ▷ᴹ ℕᶜ) (next {A = P})
next-number {Pᴹ = Pᴹ} = pairᶜ {Aᴹ = ℕᶜ} (pᶜ {Aᴹ = ℕᶜ} ∘ᴹ pᶜ {Aᴹ = Pᴹ}) (su-term (newestᶜ {Aᴹ = ℕᶜ} [ pᶜ {Aᴹ = Pᴹ} ]ᴹ refl)) refl

module _ {Γᴹ : Conᴹ Γ} {P : Ty (Γ ▷ ℕ) i} (Pᴹ : Tyᴹ (Γᴹ ▷ᴹ ℕᶜ) i P) where

  _with-number_ : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) {n} → Good (Numbers-over Ψ) n → Elem (Γᴹ ▷ᴹ ℕᶜ) Ψ (γ , n [ refl ])
  at (x with-number g) Φ ρ = (x ∣ ρ) , good (λ Φ' ρ' → val g Φ' (ρ ∘ ρ')) (λ Φ' ρ' → val-shift g Φ' (ρ ∘ ρ'))
  at-move (x with-number g) _ _ _ _ = refl

  module _ {z : Tm Γ (P [ ⟨ ze refl ⟩ ]T)} {s : Tm (Γ ▷ ℕ ▷ P) (P [ next ]T)}
    (zᴹ : Tmᴹ Γᴹ (Pᴹ [ one ze-term refl ]ᶜ) z) (sᴹ : Tmᴹ (Γᴹ ▷ᴹ ℕᶜ ▷ᴹ Pᴹ) (Pᴹ [ next-number {Pᴹ = Pᴹ} ]ᶜ) s) where

    at-number : ∀ {Ψ} (γ : Sub (cube Ψ) Γ) n → Tm (cube Ψ) (P [ γ , n [ refl ] ]T)
    at-number γ n = rec (P [ γ ↑ ]T) (z [ γ ] refl) (s [ γ ↑ ↑ ] refl) n refl

    module _ {Ψ : Cube} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) where

      Result : ∀ Φ (ρ : Φ ⇒ Ψ) n → Good (Numbers-over Φ) n → Set (lev i)
      Result Φ ρ n g = of Pᴹ Φ (γ ∘ ρ , n [ refl ]) ((x ∣ ρ) with-number g) (at-number (γ ∘ ρ) n)

      result-shift : ∀ Φ (ρ : Φ ⇒ Ψ) n (g : Good (Numbers-over Φ) n) → Result Φ ρ n g → ∀ Φ' (ρ' : Φ' ⇒ Φ) → Result Φ' (ρ ∘ ρ') (n [ ρ' ] refl) (g ∣ᵍ ρ')
      result-shift Φ ρ n g = of-shift Pᴹ Φ (γ ∘ ρ , n [ refl ]) ((x ∣ ρ) with-number g) (at-number (γ ∘ ρ) n)

      result-∘ : ∀ Φ (ρ : Φ ⇒ Ψ) n (g : Good (Numbers-over Φ) n) r Φ' (ρ' : Φ' ⇒ Φ) Φ'' (ρ'' : Φ'' ⇒ Φ') →
        result-shift Φ' (ρ ∘ ρ') (n [ ρ' ] refl) (g ∣ᵍ ρ') (result-shift Φ ρ n g r Φ' ρ') Φ'' ρ'' ≡ result-shift Φ ρ n g r Φ'' (ρ' ∘ ρ'')
      result-∘ Φ ρ n g = of-∘ Pᴹ Φ (γ ∘ ρ , n [ refl ]) ((x ∣ ρ) with-number g) (at-number (γ ∘ ρ) n)

      module At = Recursion Result result-shift result-∘

      good-results : ∀ {Φ} {ρ : Φ ⇒ Ψ} {n} {g : Good (Numbers-over Φ) n} → At.Results Φ ρ n g → Good (here Pᴹ ((x ∣ ρ) with-number g)) (at-number (γ ∘ ρ) n)
      val (good-results h) Φ' ρ' = At.res h Φ' ρ'
      val-shift (good-results h) Φ' ρ' = At.res-shift h Φ' ρ'

      with-result : ∀ Φ (ρ : Φ ⇒ Ψ) n (g : Good (Numbers-over Φ) n) → At.Results Φ ρ n g →
        Elem (Γᴹ ▷ᴹ ℕᶜ ▷ᴹ Pᴹ) Φ (γ ∘ ρ , n [ refl ] , at-number (γ ∘ ρ) n [ refl ])
      with-result Φ ρ n g h = whole {Aᴹ = Pᴹ} (((x ∣ ρ) with-number g) , good-results h)

      at-ze : ∀ Φ (ρ : Φ ⇒ Ψ) → Result Φ ρ (ze refl) good-ze
      at-ze Φ ρ = value zᴹ Φ (γ ∘ ρ) (x ∣ ρ)

      at-ze-shift : ∀ Φ (ρ : Φ ⇒ Ψ) Φ' (ρ' : Φ' ⇒ Φ) → result-shift Φ ρ (ze refl) good-ze (at-ze Φ ρ) Φ' ρ' ≡ at-ze Φ' (ρ ∘ ρ')
      at-ze-shift Φ ρ = value-shift zᴹ Φ (γ ∘ ρ) (x ∣ ρ)

      at-su : ∀ Φ (ρ : Φ ⇒ Ψ) n g → At.Results Φ ρ n g → Result Φ ρ (su n refl) (good-su g)
      at-su Φ ρ n g h = value sᴹ Φ (γ ∘ ρ , n [ refl ] , at-number (γ ∘ ρ) n [ refl ]) (with-result Φ ρ n g h)

      at-su-shift : ∀ Φ (ρ : Φ ⇒ Ψ) n g (h : At.Results Φ ρ n g) Φ' (ρ' : Φ' ⇒ Φ) →
        result-shift Φ ρ (su n refl) (good-su g) (at-su Φ ρ n g h) Φ' ρ' ≡ at-su Φ' (ρ ∘ ρ') (n [ ρ' ] refl) (g ∣ᵍ ρ') (At.later h ρ')
      at-su-shift Φ ρ n g h = value-shift sᴹ Φ (γ ∘ ρ , n [ refl ] , at-number (γ ∘ ρ) n [ refl ]) (with-result Φ ρ n g h)

      module Rec = At.Steps at-ze at-ze-shift at-su at-su-shift
      module RecLater = Later Result result-shift result-∘ at-ze at-ze-shift at-su at-su-shift

    recᶜ : {n : Tm Γ ℕ} (nᴹ : Tmᴹ Γᴹ ℕᶜ n) → Tmᴹ Γᴹ (Pᴹ [ one nᴹ refl ]ᶜ) (rec P z s n refl)
    value (recᶜ nᴹ) Ψ γ x = Rec.recurse x Ψ id (good-number nᴹ x)
    value-shift (recᶜ nᴹ) Ψ γ x Φ ρ = trans (Rec.recurse-shift x Ψ id (good-number nᴹ x) Φ ρ)
      (RecLater.same-results x ρ Φ id (good-number nᴹ (x ∣ ρ)))

    -- The results at the number before
    before : {n : Tm Γ ℕ} (nᴹ : Tmᴹ Γᴹ ℕᶜ n) → ∀ Ψ γ (x : Elem Γᴹ Ψ γ) → At.Results x Ψ id (n [ γ ] refl) (good-number nᴹ x)
    At.res (before nᴹ Ψ γ x) Φ ρ = value (recᶜ nᴹ) Φ (γ ∘ ρ) (x ∣ ρ)
    At.res-shift (before nᴹ Ψ γ x) Φ ρ = value-shift (recᶜ nᴹ) Φ (γ ∘ ρ) (x ∣ ρ)

    same-before : {n : Tm Γ ℕ} (nᴹ : Tmᴹ Γᴹ ℕᶜ n) → ∀ Ψ γ (x : Elem Γᴹ Ψ γ) → Rec.all-recurse x Ψ id (good-number nᴹ x) ≡ before nᴹ Ψ γ x
    same-before nᴹ Ψ γ x = At.results-equal x (Rec.all-recurse x Ψ id (good-number nᴹ x)) (before nᴹ Ψ γ x)
      λ Φ ρ → RecLater.same-results x ρ Φ id (good-number nᴹ (x ∣ ρ))

    recᶜ-su : {n : Tm Γ ℕ} (nᴹ : Tmᴹ Γᴹ ℕᶜ n) → ∀ Ψ γ (x : Elem Γᴹ Ψ γ) →
      Rec.recurse x Ψ id (good-su (good-number nᴹ x)) ≡ at-su x Ψ id (n [ γ ] refl) (good-number nᴹ x) (before nᴹ Ψ γ x)
    recᶜ-su {n} nᴹ Ψ γ x = trans (Rec.recurse-su x Ψ id (good-number nᴹ x))
      (cong (at-su x Ψ id (n [ γ ] refl) (good-number nᴹ x)) (same-before nᴹ Ψ γ x))

numbers : Numbers
numbers = record
  { ℕᴹ = ℕᶜ
  ; zeᴹ = λ e → retype {Aᴹ = ℕᶜ} e ze-term
  ; suᴹ = λ nᴹ e → retype {Aᴹ = ℕᶜ} e (su-term nᴹ)
  ; ℕ[]ᴹ = refl
  ; ze[]ᴹ = λ { refl refl e'' → refl }
  ; su[]ᴹ = λ { refl refl f e'' → refl }
  ; recᴹ = λ Pᴹ h a b c zᴹ sᴹ nᴹ d → retype {Aᴹ = Pᴹ [ one nᴹ refl ]ᶜ} d (recᶜ Pᴹ zᴹ sᴹ nᴹ)
  ; reczeᴹ = λ { h a b c e refl d' → refl }
  ; recsuᴹ = λ { {Pᴹ = Pᴹ} h a b c {zᴹ = zᴹ} {tᴹ = sᴹ} {nᴹ = nᴹ} e refl d' → tm-equal _ _ λ Ψ γ x → recᶜ-su Pᴹ zᴹ sᴹ nᴹ Ψ γ x }
  ; rec[]ᴹ = λ { h a b c refl refl a' k m h' b' c' v l w d' → refl }
  }
