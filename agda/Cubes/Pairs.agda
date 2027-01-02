module Cubes.Pairs (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Pairs
open import Model.Sorts using (Σω; fst; snd; _,_; fstω)
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Model.Pairs sorts substitutions contexts
open import Cubes.Faces Variables using (same-term)

-- What is said about both parts of a pair
record Both {ℓ} (F : Set ℓ) (S : F → Set ℓ) : Set ℓ where
  constructor both
  field
    first-part : F
    second-part : S first-part
open Both public

both-equal : ∀ {ℓ} {F : Set ℓ} {S : F → Set ℓ} {a a' : F} (e : a ≡ a') {b : S a} {b' : S a'} → carry₀ (λ a _ → S a) b e ≡ b' → both {S = S} a b ≡ both a' b'
both-equal refl refl = refl

module _ {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} (Aᴹ : Tyᴹ Γᴹ i A) (Bᴹ : Tyᴹ (Γᴹ ▷ᴹ Aᴹ) i B) where

  Second-part : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) (a : Tm (cube Ψ) (A [ γ ]T)) (b : Tm (cube Ψ) (B [ _,_[_] {A = A} γ a refl ]T)) → Good (here Aᴹ x) a → Set (lev i)
  Second-part Ψ γ x a b g = of Bᴹ Ψ (_,_[_] {A = A} γ a refl) (whole {Aᴹ = Aᴹ} (x , g)) b

  Σᶜ : Tyᴹ Γᴹ i (Σ A B)
  of Σᶜ Ψ γ x u = Both (Good (here Aᴹ x) (part₁ {A = A [ γ ]T} {B [ γ ↑ ]T} u refl refl))
    (Second-part Ψ γ x (part₁ {A = A [ γ ]T} {B [ γ ↑ ]T} u refl refl) (part₂ {A = A [ γ ]T} {B [ γ ↑ ]T} u refl refl))
  of-shift Σᶜ Ψ γ x u (both a b) Φ ρ = both (a ∣ᵍ ρ)
    (of-shift Bᴹ Ψ (_,_[_] {A = A} γ (part₁ {A = A [ γ ]T} {B [ γ ↑ ]T} u refl refl) refl) (whole {Aᴹ = Aᴹ} (x , a)) (part₂ {A = A [ γ ]T} {B [ γ ↑ ]T} u refl refl) b Φ ρ)
  of-id Σᶜ Ψ γ x u (both a b) = both-equal refl
    (of-id Bᴹ Ψ (_,_[_] {A = A} γ (part₁ {A = A [ γ ]T} {B [ γ ↑ ]T} u refl refl) refl) (whole {Aᴹ = Aᴹ} (x , a)) (part₂ {A = A [ γ ]T} {B [ γ ↑ ]T} u refl refl) b)
  of-∘ Σᶜ Ψ γ x u (both a b) Φ ρ Φ' ρ' = both-equal refl
    (of-∘ Bᴹ Ψ (_,_[_] {A = A} γ (part₁ {A = A [ γ ]T} {B [ γ ↑ ]T} u refl refl) refl) (whole {Aᴹ = Aᴹ} (x , a)) (part₂ {A = A [ γ ]T} {B [ γ ↑ ]T} u refl refl) b Φ ρ Φ' ρ')

module _ {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ (Γᴹ ▷ᴹ Aᴹ) i B} where

  pairedᶜ : {t : Tm Γ A} {u : Tm Γ (B [ ⟨ t ⟩ ]T)} (tᴹ : Tmᴹ Γᴹ Aᴹ t) → Tmᴹ Γᴹ (Bᴹ [ one tᴹ refl ]ᶜ) u → Tmᴹ Γᴹ (Σᶜ Aᴹ Bᴹ) (pair {A = A} {B} t u refl)
  pairedᶜ tᴹ uᴹ = tm (λ Ψ γ x → both (values tᴹ x) (value uᴹ Ψ γ x)) (λ Ψ γ x Φ ρ → both-equal refl (value-shift uᴹ Ψ γ x Φ ρ))

  -- The parts of a term whose type is only equal to the type of pairs
  module _ {C : Ty Γ i} {Cᴹ : Tyᴹ Γᴹ i C} (e : Cᴹ is Σᶜ Aᴹ Bᴹ) where

    front : ∀ {Ψ} (γ : Sub (cube Ψ) Γ) → Tm (cube Ψ) (C [ γ ]T) → Tm (cube Ψ) (A [ γ ]T)
    front γ t = part₁ {A = A [ γ ]T} {B [ γ ↑ ]T} t (cong (_[ γ ]T) (fstω e)) refl

    back : ∀ {Ψ} (γ : Sub (cube Ψ) Γ) (t : Tm (cube Ψ) (C [ γ ]T)) → Tm (cube Ψ) (B [ _,_[_] {A = A} γ (front γ t) refl ]T)
    back γ t = part₂ {A = A [ γ ]T} {B [ γ ↑ ]T} t (cong (_[ γ ]T) (fstω e)) refl

    Parts : ∀ Ψ γ → Elem Γᴹ Ψ γ → Tm (cube Ψ) (C [ γ ]T) → Set (lev i)
    Parts Ψ γ x t = Both (Good (here Aᴹ x) (front γ t)) (Second-part Aᴹ Bᴹ Ψ γ x (front γ t) (back γ t))

    parts-shift : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) t → Parts Ψ γ x t → ∀ Φ (ρ : Φ ⇒ Ψ) → Parts Φ (γ ∘ ρ) (x ∣ ρ) (t [ ρ ] refl)
    parts-shift Ψ γ x t (both a b) Φ ρ = both (a ∣ᵍ ρ) (of-shift Bᴹ Ψ (_,_[_] {A = A} γ (front γ t) refl) (whole {Aᴹ = Aᴹ} (x , a)) (back γ t) b Φ ρ)

  opened : {C : Ty Γ i} {Cᴹ : Tyᴹ Γᴹ i C} (e : Cᴹ is Σᶜ Aᴹ Bᴹ) → ∀ Ψ γ (x : Elem Γᴹ Ψ γ) t → of Cᴹ Ψ γ x t → Parts {Cᴹ = Cᴹ} e Ψ γ x t
  opened e Ψ γ x t tᴹ = carry (λ X e → (t : Tm (cube Ψ) (fst X [ γ ]T)) → of (snd X) Ψ γ x t → Parts {Cᴹ = snd X} (symω e) Ψ γ x t) (λ t tᴹ → tᴹ) (symω e) t tᴹ

  opened-shift : {C : Ty Γ i} {Cᴹ : Tyᴹ Γᴹ i C} (e : Cᴹ is Σᶜ Aᴹ Bᴹ) → ∀ Ψ γ (x : Elem Γᴹ Ψ γ) t (tᴹ : of Cᴹ Ψ γ x t) Φ (ρ : Φ ⇒ Ψ) →
    parts-shift {Cᴹ = Cᴹ} e Ψ γ x t (opened {Cᴹ = Cᴹ} e Ψ γ x t tᴹ) Φ ρ ≡ opened {Cᴹ = Cᴹ} e Φ (γ ∘ ρ) (x ∣ ρ) (t [ ρ ] refl) (of-shift Cᴹ Ψ γ x t tᴹ Φ ρ)
  opened-shift refl Ψ γ x t tᴹ Φ ρ = refl

  module _ {C : Ty Γ i} {t : Tm Γ C} {Cᴹ : Tyᴹ Γᴹ i C} (tᴹ : Tmᴹ Γᴹ Cᴹ t) (e : Cᴹ is Σᶜ Aᴹ Bᴹ) where

    parts-of : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) → Parts {Cᴹ = Cᴹ} e Ψ γ x (t [ γ ] refl)
    parts-of Ψ γ x = opened {Cᴹ = Cᴹ} e Ψ γ x (t [ γ ] refl) (value tᴹ Ψ γ x)

    parts-of-shift : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) Φ (ρ : Φ ⇒ Ψ) → parts-shift {Cᴹ = Cᴹ} e Ψ γ x (t [ γ ] refl) (parts-of Ψ γ x) Φ ρ ≡ parts-of Φ (γ ∘ ρ) (x ∣ ρ)
    parts-of-shift Ψ γ x Φ ρ = trans (opened-shift {Cᴹ = Cᴹ} e Ψ γ x (t [ γ ] refl) (value tᴹ Ψ γ x) Φ ρ)
      (cong (opened {Cᴹ = Cᴹ} e Φ (γ ∘ ρ) (x ∣ ρ) (t [ γ ∘ ρ ] refl)) (value-shift tᴹ Ψ γ x Φ ρ))

    part₁ᶜ : Tmᴹ Γᴹ Aᴹ (part₁ {A = A} {B} t (fstω e) refl)
    part₁ᶜ = tm (λ Ψ γ x → val (first-part (parts-of Ψ γ x)) Ψ id)
      (λ Ψ γ x Φ ρ → trans (val-shift (first-part (parts-of Ψ γ x)) Ψ id Φ ρ) (cong (λ v → val (first-part v) Φ id) (parts-of-shift Ψ γ x Φ ρ)))

    first-values : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) → first-part (parts-of Ψ γ x) ≡ values part₁ᶜ x
    first-values {Ψ} {γ} x = good-equal _ _ λ Φ ρ → cong (λ v → val (first-part v) Φ id) (parts-of-shift Ψ γ x Φ ρ)

    part₂ᶜ : Tmᴹ Γᴹ (Bᴹ [ one part₁ᶜ refl ]ᶜ) (part₂ {A = A} {B} t (fstω e) refl)
    part₂ᶜ = tm (λ Ψ γ x → moved Ψ γ x (first-values x) (second-part (parts-of Ψ γ x)))
        (λ Ψ γ x Φ ρ → shifted Ψ γ x Φ ρ (first-values x) (parts-of-shift Ψ γ x Φ ρ) (first-values (x ∣ ρ)))
      where
      S : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) → Good (here Aᴹ x) (front {Cᴹ = Cᴹ} e γ (t [ γ ] refl)) → Set (lev i)
      S Ψ γ x g = Second-part Aᴹ Bᴹ Ψ γ x (front {Cᴹ = Cᴹ} e γ (t [ γ ] refl)) (back {Cᴹ = Cᴹ} e γ (t [ γ ] refl)) g
      moved : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) {g h : Good (here Aᴹ x) (front {Cᴹ = Cᴹ} e γ (t [ γ ] refl))} → g ≡ h → S Ψ γ x g → S Ψ γ x h
      moved Ψ γ x e v = carry₀ (λ g _ → S Ψ γ x g) v e
      shifted : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) Φ (ρ : Φ ⇒ Ψ) {v : Parts {Cᴹ = Cᴹ} e Ψ γ x (t [ γ ] refl)} {g : Good (here Aᴹ x) (front {Cᴹ = Cᴹ} e γ (t [ γ ] refl))} (a : first-part v ≡ g)
        {w : Parts {Cᴹ = Cᴹ} e Φ (γ ∘ ρ) (x ∣ ρ) (t [ γ ∘ ρ ] refl)} → parts-shift {Cᴹ = Cᴹ} e Ψ γ x (t [ γ ] refl) v Φ ρ ≡ w → (a' : first-part w ≡ g ∣ᵍ ρ) →
        of-shift Bᴹ Ψ (_,_[_] {A = A} γ (front {Cᴹ = Cᴹ} e γ (t [ γ ] refl)) refl) (whole {Aᴹ = Aᴹ} (x , g)) (back {Cᴹ = Cᴹ} e γ (t [ γ ] refl)) (moved Ψ γ x a (second-part v)) Φ ρ
          ≡ moved Φ (γ ∘ ρ) (x ∣ ρ) a' (second-part w)
      shifted Ψ γ x Φ ρ refl refl a' = refl

  -- Carrying a value only depends on what is said about the two terms.
  carried-says : ∀ {ℓ m} {T : Set m} (P : T → Set ℓ) {u w : T} (v : P u) (e : u ≡ w) → carry₀ (λ w _ → P w) v e ≡ carry₀ (λ S _ → S) v (cong P e)
  carried-says P v refl = refl

  parts-again : {t : Tm Γ (Σ A B)} (tᴹ : Tmᴹ Γᴹ (Σᶜ Aᴹ Bᴹ) t) → _≡ω_ {A = Σω (Tm Γ (Σ A B)) (Tmᴹ Γᴹ (Σᶜ Aᴹ Bᴹ))}
    (_ , pairedᶜ (part₁ᶜ tᴹ refl) (part₂ᶜ tᴹ refl)) (t , tᴹ)
  parts-again {t = t} tᴹ = same-term {Aᴹ = Σᶜ Aᴹ Bᴹ} (pair-parts {t = t}) λ Ψ γ x →
      trans (carried-says (of (Σᶜ Aᴹ Bᴹ) Ψ γ x) (value (pairedᶜ (part₁ᶜ tᴹ refl) (part₂ᶜ tᴹ refl)) Ψ γ x) (cong (λ v → v [ γ ] refl) (pair-parts {t = t})))
        (sym (both-equal (first-values tᴹ refl x) refl))

pairs : Pairs
pairs = record
  { Σᴹ = Σᶜ
  ; pairᴹ = λ {Aᴹ = Aᴹ} {Bᴹ = Bᴹ} tᴹ a uᴹ e → retype {Aᴹ = Σᶜ Aᴹ Bᴹ} e (pairedᶜ {Aᴹ = Aᴹ} {Bᴹ} tᴹ uᴹ)
  ; part₁ᴹ = λ {Aᴹ = Aᴹ} {Bᴹ = Bᴹ} tᴹ e d → retype {Aᴹ = Aᴹ} d (part₁ᶜ {Aᴹ = Aᴹ} {Bᴹ} tᴹ e)
  ; part₂ᴹ = λ {Aᴹ = Aᴹ} {Bᴹ = Bᴹ} tᴹ e a d → retype {Aᴹ = Bᴹ [ one (part₁ᶜ {Aᴹ = Aᴹ} {Bᴹ} tᴹ e) refl ]ᶜ} d (part₂ᶜ {Aᴹ = Aᴹ} {Bᴹ} tᴹ e)
  ; Σ[]ᴹ = λ l → refl
  ; pair[]ᴹ = λ { l a refl refl b g e'' → refl }
  ; part₁[]ᴹ = λ { l refl refl refl f d' → refl }
  ; part₂[]ᴹ = λ { l refl a refl refl f b d' → refl }
  ; part₁-pairᴹ = λ { a refl e' refl d' → refl }
  ; part₂-pairᴹ = λ { a a' refl e' refl d' → refl }
  ; pair-partsᴹ = λ {Aᴹ = Aᴹ} {Bᴹ} {tᴹ} a → parts-again {Aᴹ = Aᴹ} {Bᴹ} tᴹ
  }
