module Cubes.Contexts (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Model.Sorts using (Σω; fst; snd; _,_; fstω)
open import Cubes.Base Variables
open Substitutions substitutions public
open import Model.Contexts sorts substitutions public

record ⊤ω : Setω where
  constructor tt

record Extended (Γᴹ : Conᴹ Γ) {A : Ty Γ i} (Aᴹ : Tyᴹ Γᴹ i A) (Ψ : Cube) (γ : Sub (cube Ψ) (Γ ▷ A)) : Setω where
  constructor _,_
  field
    rest : Elem Γᴹ Ψ (p ∘ γ)
    last : Good (here Aᴹ rest) (q refl [ γ ] refl)
open Extended public

emptyᶜ : Conᴹ ◇
emptyᶜ = con (λ _ _ → ⊤ω) (λ _ _ _ _ _ → tt)

extendᶜ : (Γᴹ : Conᴹ Γ) {A : Ty Γ i} → Tyᴹ Γᴹ i A → Conᴹ (Γ ▷ A)
on (extendᶜ Γᴹ Aᴹ) = Extended Γᴹ Aᴹ
move (extendᶜ Γᴹ Aᴹ) Ψ γ x Φ ρ = (rest x ∣ ρ) , (last x ∣ᵍ ρ)

extendIᶜ : Conᴹ Γ → Conᴹ (Γ ▷I)
on (extendIᶜ Γᴹ) Ψ γ = Elem Γᴹ Ψ (pI ∘ γ)
move (extendIᶜ Γᴹ) Ψ γ x Φ ρ = x ∣ ρ

-- An element of a context with a new place, at every place
wholeI : {Γᴹ : Conᴹ Γ} {Ψ : Cube} {γ : Sub (cube Ψ) Γ} → Elem Γᴹ Ψ γ → (r : Int (cube Ψ)) → Elem (extendIᶜ Γᴹ) Ψ (γ ,I r)
at (wholeI x r) Φ ρ = x ∣ ρ
at-move (wholeI x r) _ _ _ _ = refl

module _ {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {Aᴹ : Tyᴹ Γᴹ i A} where

  whole : ∀ {Ψ} {γ : Sub (cube Ψ) (Γ ▷ A)} → Extended Γᴹ Aᴹ Ψ γ → Elem (extendᶜ Γᴹ Aᴹ) Ψ γ
  at (whole z) Φ ρ = (rest z ∣ ρ) , (last z ∣ᵍ ρ)
  at-move (whole z) Φ ρ Φ' ρ' = refl

  whole-at : ∀ {Ψ} {γ : Sub (cube Ψ) (Γ ▷ A)} (x : Elem (extendᶜ Γᴹ Aᴹ) Ψ γ) → whole (at x Ψ id) ≡ω x
  whole-at {Ψ} x = elem-equal _ x λ Φ ρ → at-move x Ψ id Φ ρ

  pᶜ : Subᴹ (extendᶜ Γᴹ Aᴹ) Γᴹ p
  pᶜ = sub (λ Ψ γ x → at (rest (at x Ψ id)) Ψ id)
    (λ Ψ γ x Φ ρ → transω (at-move (rest (at x Ψ id)) Ψ id Φ ρ) (congω (λ z → at (rest z) Φ id) (at-move x Ψ id Φ ρ)))

  rests : ∀ {Ψ} {γ : Sub (cube Ψ) (Γ ▷ A)} (x : Elem (extendᶜ Γᴹ Aᴹ) Ψ γ) → rest (at x Ψ id) ≡ω go pᶜ x
  rests {Ψ} x = elem-equal _ _ λ Φ ρ → congω (λ z → at (rest z) Φ id) (at-move x Ψ id Φ ρ)

  -- To show something about every element, it is enough to look at those that come from one pair.
  from-pair : (P : ∀ {Ψ} {γ : Sub (cube Ψ) (Γ ▷ A)} → Elem (extendᶜ Γᴹ Aᴹ) Ψ γ → Prop) →
    (∀ {Ψ} {γ : Sub (cube Ψ) (Γ ▷ A)} (z : Extended Γᴹ Aᴹ Ψ γ) → P (whole z)) → ∀ {Ψ} {γ : Sub (cube Ψ) (Γ ▷ A)} (x : Elem (extendᶜ Γᴹ Aᴹ) Ψ γ) → P x
  from-pair P h {Ψ} x = moved (whole-at x) (h (at x Ψ id))
    where
    moved : ∀ {y} → y ≡ω x → P y → P x
    moved refl h = h

  newestᶜ : Tmᴹ (extendᶜ Γᴹ Aᴹ) (Aᴹ [ pᶜ ]ᶜ) (q refl)
  newestᶜ = tm newest-value λ Ψ γ x Φ ρ → from-pair
      (λ {Ψ} {γ} x → ∀ Φ (ρ : Φ ⇒ Ψ) → of-shift (Aᴹ [ pᶜ ]ᶜ) Ψ γ x (q refl [ γ ] refl) (newest-value Ψ γ x) Φ ρ ≡ newest-value Φ (γ ∘ ρ) (x ∣ ρ))
      (λ {Ψ} z Φ ρ → val-shift (last z) Ψ id Φ ρ) x Φ ρ
    where
    newest-value : ∀ Ψ γ (x : Elem (extendᶜ Γᴹ Aᴹ) Ψ γ) → of Aᴹ Ψ (p ∘ γ) (go pᶜ x) (q refl [ γ ] refl)
    newest-value Ψ γ x = carry (λ y _ → of Aᴹ Ψ (p ∘ γ) y (q refl [ γ ] refl)) (val (last (at x Ψ id)) Ψ id) (rests x)

  qᶜ : {X : Ty (Γ ▷ A) i} {Xᴹ : Tyᴹ (extendᶜ Γᴹ Aᴹ) i X} (e : Xᴹ is Aᴹ [ pᶜ ]ᶜ) → Tmᴹ (extendᶜ Γᴹ Aᴹ) Xᴹ (q (fstω e))
  qᶜ {Xᴹ = Xᴹ} e = tm (λ Ψ γ x → named e (value newestᶜ Ψ γ x)) (λ Ψ γ x Φ ρ → trans (named-shift e Ψ γ x _ Φ ρ) (cong (named e) (value-shift newestᶜ Ψ γ x Φ ρ)))
    where
    named : {X : Ty (Γ ▷ A) i} {Xᴹ : Tyᴹ (extendᶜ Γᴹ Aᴹ) i X} (e : Xᴹ is Aᴹ [ pᶜ ]ᶜ) {Ψ : Cube} {γ : Sub (cube Ψ) (Γ ▷ A)} {x : Elem (extendᶜ Γᴹ Aᴹ) Ψ γ} →
      of (Aᴹ [ pᶜ ]ᶜ) Ψ γ x (q refl [ γ ] refl) → of Xᴹ Ψ γ x (q (fstω e) [ γ ] refl)
    named e {Ψ} {γ} {x} v = carry (λ X e → of (snd X) Ψ γ x (q (sym (fstω e)) [ γ ] refl)) v (symω e)
    named-shift : {X : Ty (Γ ▷ A) i} {Xᴹ : Tyᴹ (extendᶜ Γᴹ Aᴹ) i X} (e : Xᴹ is Aᴹ [ pᶜ ]ᶜ) → ∀ Ψ γ (x : Elem (extendᶜ Γᴹ Aᴹ) Ψ γ)
      (v : of (Aᴹ [ pᶜ ]ᶜ) Ψ γ x (q refl [ γ ] refl)) Φ (ρ : Φ ⇒ Ψ) →
      of-shift Xᴹ Ψ γ x (q (fstω e) [ γ ] refl) (named {Xᴹ = Xᴹ} e v) Φ ρ ≡ named {Xᴹ = Xᴹ} e (of-shift (Aᴹ [ pᶜ ]ᶜ) Ψ γ x (q refl [ γ ] refl) v Φ ρ)
    named-shift refl Ψ γ x v Φ ρ = refl

pairᶜ : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {A : Ty Γ i} {Aᴹ : Tyᴹ Γᴹ i A} {σ : Sub Δ Γ} {X : Ty Δ i} {Xᴹ : Tyᴹ Δᴹ i X} {t : Tm Δ X}
  (σᴹ : Subᴹ Δᴹ Γᴹ σ) → Tmᴹ Δᴹ Xᴹ t → (e : Xᴹ is Aᴹ [ σᴹ ]ᶜ) → Subᴹ Δᴹ (extendᶜ Γᴹ Aᴹ) (σ , t [ fstω e ])
to (pairᶜ {Aᴹ = Aᴹ} {Xᴹ = Xᴹ} σᴹ tᴹ e) Ψ γ x = go σᴹ x , values (retype {Aᴹ = Xᴹ} {Bᴹ = Aᴹ [ σᴹ ]ᶜ} (symω e) tᴹ) x
to-move (pairᶜ σᴹ tᴹ e) Ψ γ x Φ ρ = refl

pq-equal : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {Aᴹ : Tyᴹ Γᴹ i A} {Ψ : Cube} {γ : Sub (cube Ψ) (Γ ▷ A)} (x : Elem (extendᶜ Γᴹ Aᴹ) Ψ γ) →
  _≡ω_ {A = Extended Γᴹ Aᴹ Ψ γ} (go (pᶜ {Aᴹ = Aᴹ}) x , values (newestᶜ {Aᴹ = Aᴹ}) x) (at x Ψ id)
pq-equal {Γᴹ = Γᴹ} {Aᴹ = Aᴹ} = from-pair {Aᴹ = Aᴹ}
  (λ {Ψ} {γ} x → _≡ω_ {A = Extended Γᴹ Aᴹ Ψ γ} (go (pᶜ {Aᴹ = Aᴹ}) x , values (newestᶜ {Aᴹ = Aᴹ}) x) (at x Ψ id)) (λ z → refl)

onto-empty : {Γᴹ : Conᴹ Γ} {σ : Sub Γ ◇} {σᴹ : Subᴹ Γᴹ emptyᶜ σ} → σ ≡ ε →
  _≡ω_ {A = Σω (Sub Γ ◇) (Subᴹ Γᴹ emptyᶜ)} (σ , σᴹ) (ε , sub (λ _ _ _ → tt) (λ _ _ _ _ _ → refl))
onto-empty refl = refl

contexts : Contexts
contexts = record
  { ◇ᴹ = emptyᶜ
  ; εᴹ = sub (λ _ _ _ → tt) (λ _ _ _ _ _ → refl)
  ; ε∘ᴹ = refl
  ; ◇ηᴹ = onto-empty ◇η
  ; _▷ᴹ_ = λ Γᴹ Aᴹ → extendᶜ Γᴹ Aᴹ
  ; pᴹ = pᶜ
  ; qᴹ = λ {Xᴹ = Xᴹ} e → qᶜ {Xᴹ = Xᴹ} e
  ; _,ᴹ_[_] = λ {Aᴹ = Aᴹ} σᴹ tᴹ e → pairᶜ {Aᴹ = Aᴹ} σᴹ tᴹ e
  ; ,∘ᴹ = λ { refl a → refl }
  ; p∘ᴹ = λ e → refl
  ; q[]ᴹ = λ { refl refl refl c → refl }
  ; pqᴹ = λ { {Aᴹ = Aᴹ} refl b → sub-equal _ _ λ Ψ γ x → pq-equal {Aᴹ = Aᴹ} x }
  ; pq∘ᴹ = λ { {Aᴹ = Aᴹ} {σᴹ = σᴹ} refl refl c → sub-equal _ _ λ Ψ γ x → pq-equal {Aᴹ = Aᴹ} (go σᴹ x) }
  ; _▷Iᴹ = extendIᶜ
  ; pIᴹ = sub (λ Ψ γ x → at (at x Ψ id) Ψ id) (λ Ψ γ x Φ ρ → transω (at-move (at x Ψ id) Ψ id Φ ρ) (congω (λ z → at z Φ id) (at-move x Ψ id Φ ρ)))
  ; qIᴹ = int
  ; _,Iᴹ_ = λ σᴹ _ → sub (λ Ψ γ x → go σᴹ x) (λ _ _ _ _ _ → refl)
  ; startᴹ = int
  ; finishᴹ = int
  ; ,I∘ᴹ = refl
  ; pI∘ᴹ = refl
  ; qI[]ᴹ = refl
  ; pqIᴹ = λ {Γᴹ = Γᴹ} → sub-equal _ _ λ Ψ γ x → place-equal x
  ; pqI∘ᴹ = λ {σᴹ = σᴹ} → sub-equal _ _ λ Ψ γ x → place-equal (go σᴹ x)
  ; start[]ᴹ = refl
  ; finish[]ᴹ = refl
  }
  where
  place-equal : {Γᴹ : Conᴹ Γ} {Ψ : Cube} {γ : Sub (cube Ψ) (Γ ▷I)} (x : Elem (extendIᶜ Γᴹ) Ψ γ) →
    _≡ω_ {A = Elem Γᴹ Ψ (pI ∘ γ)} (elem (λ Φ ρ → at (at x Φ ρ) Φ id) (λ Φ ρ Φ' ρ' → transω (at-move (at x Φ ρ) Φ id Φ' ρ') (congω (λ z → at z Φ' id) (at-move x Φ ρ Φ' ρ')))) (at x Ψ id)
  place-equal {Ψ = Ψ} x = elem-equal _ _ λ Φ ρ → symω (congω (λ z → at z Φ id) (at-move x Ψ id Φ ρ))
