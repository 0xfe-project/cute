module Cubes.Faces where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Model.Sorts using (Σω; fst; snd; _,_; fstω)
open import Decided using (Which; by-first; by-second; which; ends-apart; ⊥ᵖ)
open import Cubes.Base
open import Cubes.Contexts
open Contexts contexts
open import Model.Places sorts substitutions contexts

same-place : {Γᴹ : Conᴹ Γ} {r s : Int Γ} → r ≡ s → _is-place_ {Γᴹ = Γᴹ} {r} {s} int int
same-place refl = refl

places : Places
places = record
  { oppositeᴹ = λ _ → int ; _∪ᴹ_ = λ _ _ → int ; _∩ᴹ_ = λ _ _ → int
  ; opposite[]ᴹ = refl ; ∪[]ᴹ = refl ; ∩[]ᴹ = refl ; opposite-startᴹ = refl ; opposite-finishᴹ = refl
  ; opposite-oppositeᴹ = refl ; opposite-∪ᴹ = refl ; opposite-∩ᴹ = refl
  ; start-∪ᴹ = refl ; ∪-startᴹ = refl ; finish-∪ᴹ = refl ; ∪-finishᴹ = refl
  ; start-∩ᴹ = refl ; ∩-startᴹ = refl ; finish-∩ᴹ = refl ; ∩-finishᴹ = refl
  ; ∪-swapᴹ = λ {r = r} {s = s} _ _ → same-place (∪-swap r s)
  ; ∪-regroupᴹ = λ {r = r} {s} {t} _ _ _ → same-place (∪-regroup r s t)
  ; ∪-absorbsᴹ = λ {r = r} {s = s} _ _ → same-place (∪-absorbs r s)
  ; ∩-over-∪ᴹ = λ {r = r} {s} {t} _ _ _ → same-place (∩-over-∪ r s t)
  }

open import Model.Faces sorts substitutions contexts places

-- A replacement that reaches a face carries the proof itself, so nothing more is said about it.
faceᶜ : Conᴹ Γ → (r : Int Γ) → Conᴹ (Γ ▷F r)
on (faceᶜ Γᴹ r) Ψ γ = Elem Γᴹ Ψ (pF ∘ γ)
move (faceᶜ Γᴹ r) Ψ γ x Φ ρ = x ∣ ρ

outᶜ : {Γᴹ : Conᴹ Γ} {r : Int Γ} → Subᴹ (faceᶜ Γᴹ r) Γᴹ pF
to outᶜ Ψ γ x = at (at x Ψ id) Ψ id
to-move outᶜ Ψ γ x Φ ρ = transω (at-move (at x Ψ id) Ψ id Φ ρ) (congω (λ z → at z Φ id) (at-move x Ψ id Φ ρ))

intoᶜ : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {r : Int Γ} {σ : Sub Δ Γ} → Subᴹ Δᴹ Γᴹ σ → (e : r [ σ ]I ≡ finish) → Subᴹ Δᴹ (faceᶜ Γᴹ r) (σ ,F e)
to (intoᶜ σᴹ e) Ψ γ x = go σᴹ x
to-move (intoᶜ σᴹ e) Ψ γ x Φ ρ = refl

face-equal : {Γᴹ : Conᴹ Γ} {r : Int Γ} {Ψ : Cube} {γ : Sub (cube Ψ) (Γ ▷F r)} (x : Elem (faceᶜ Γᴹ r) Ψ γ) → go (outᶜ {r = r}) x ≡ω at x Ψ id
face-equal {Ψ = Ψ} x = elem-equal _ _ λ Φ ρ → symω (congω (λ z → at z Φ id) (at-move x Ψ id Φ ρ))

onto : {Γᴹ : Conᴹ Γ} {r : Int Γ} {Ψ : Cube} {γ : Sub (cube Ψ) Γ} → Elem Γᴹ Ψ γ → (f : r [ γ ]I ≡ finish) → Elem (faceᶜ Γᴹ r) Ψ (γ ,F f)
at (onto x f) Φ ρ = x ∣ ρ
at-move (onto x f) Φ ρ Φ' ρ' = refl

-- Terms are equal over a model when they are equal and their values are.
same-term : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {Aᴹ : Tyᴹ Γᴹ i A} {t u : Tm Γ A} {tᴹ : Tmᴹ Γᴹ Aᴹ t} {uᴹ : Tmᴹ Γᴹ Aᴹ u} (e : t ≡ u) →
  (∀ Ψ γ (x : Elem Γᴹ Ψ γ) → carry₀ (λ v _ → of Aᴹ Ψ γ x v) (value tᴹ Ψ γ x) (cong (λ v → v [ γ ] refl) e) ≡ value uᴹ Ψ γ x) →
  _≡ω_ {A = Σω (Tm Γ A) (Tmᴹ Γᴹ Aᴹ)} (t , tᴹ) (u , uᴹ)
same-term {Γ = Γ} {Γᴹ = Γᴹ} {A} {Aᴹ} {t} {tᴹ = tᴹ} {uᴹ} refl h = with-term (tm-equal tᴹ uᴹ h)
  where
  with-term : {f g : Tmᴹ Γᴹ Aᴹ t} → f ≡ω g → _≡ω_ {A = Σω (Tm Γ A) (Tmᴹ Γᴹ Aᴹ)} (t , f) (t , g)
  with-term refl = refl

value-of-same : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {Aᴹ : Tyᴹ Γᴹ i A} {t u : Tm Γ A} {tᴹ : Tmᴹ Γᴹ Aᴹ t} {uᴹ : Tmᴹ Γᴹ Aᴹ u} →
  _≡ω_ {A = Σω (Tm Γ A) (Tmᴹ Γᴹ Aᴹ)} (t , tᴹ) (u , uᴹ) → ∀ Ψ γ (x : Elem Γᴹ Ψ γ) {z} (e : t [ γ ] refl ≡ z) (f : u [ γ ] refl ≡ z) →
  carry₀ (λ v _ → of Aᴹ Ψ γ x v) (value tᴹ Ψ γ x) e ≡ carry₀ (λ v _ → of Aᴹ Ψ γ x v) (value uᴹ Ψ γ x) f
value-of-same refl Ψ γ x e f = refl

carried-shift : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} (Aᴹ : Tyᴹ Γᴹ i A) → ∀ Ψ γ (x : Elem Γᴹ Ψ γ) {v w} (vᴹ : of Aᴹ Ψ γ x v) (e : v ≡ w) Φ (ρ : Φ ⇒ Ψ) →
  of-shift Aᴹ Ψ γ x w (carry₀ (λ v _ → of Aᴹ Ψ γ x v) vᴹ e) Φ ρ ≡
    carry₀ (λ v _ → of Aᴹ Φ (γ ∘ ρ) (x ∣ ρ) v) (of-shift Aᴹ Ψ γ x v vᴹ Φ ρ) (cong (λ v → v [ ρ ] refl) e)
carried-shift Aᴹ Ψ γ x vᴹ refl Φ ρ = refl

pick : ∀ {ℓ} {r s : Int Γ} {S : Set ℓ} → Which r s → (r ≡ finish → S) → (s ≡ finish → S) → S
pick (by-first f) a b = a f
pick (by-second g) a b = b g

there-and-back : ∀ {ℓ m} {A : Set m} (P : A → Set ℓ) {x y : A} (u : P x) (e : x ≡ y) (e' : y ≡ x) → carry₀ (λ v _ → P v) (carry₀ (λ v _ → P v) u e) e' ≡ u
there-and-back P u refl e' = refl

nothing : ∀ {ℓ} {S : Set ℓ} → ⊥ᵖ → S
nothing ()

module Parts {Γ : Con} {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {Aᴹ : Tyᴹ Γᴹ i A} {r s : Int Γ} (h : r ∪ s ≡ finish)
  {t : Tm (Γ ▷F r) (A [ pF ]T)} {u : Tm (Γ ▷F s) (A [ pF ]T)} (tᴹ : Tmᴹ (faceᶜ Γᴹ r) (Aᴹ [ outᶜ ]ᶜ) t) (uᴹ : Tmᴹ (faceᶜ Γᴹ s) (Aᴹ [ outᶜ ]ᶜ) u)
  (a : t [ pF ] refl ≡ u [ second ] refl)
  (meet : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) (f : r [ γ ]I ≡ finish) (g : s [ γ ]I ≡ finish) {z} (e : t [ γ ,F f ] refl ≡ z) (e' : u [ γ ,F g ] refl ≡ z) →
    carry₀ (λ v _ → of Aᴹ Ψ γ x v) (value tᴹ Ψ (γ ,F f) (onto x f)) e ≡ carry₀ (λ v _ → of Aᴹ Ψ γ x v) (value uᴹ Ψ (γ ,F g) (onto x g)) e')
  where

  whole-term : Tm Γ A
  whole-term = split {A = A} {r} {s} h t u a refl

  on-first : ∀ Ψ (γ : Sub (cube Ψ) Γ) (f : r [ γ ]I ≡ finish) → t [ γ ,F f ] refl ≡ whole-term [ γ ] refl
  on-first Ψ γ f = sym (split-first {A = A [ γ ]T} {r = r [ γ ]I} {s [ γ ]I} {cong (_[ γ ]I) h} {t [ γ ↑F ] refl} {u [ γ ↑F ] refl}
    {cong (λ v → v [ γ ↑F ↑F ] refl) a} f)

  on-second : ∀ Ψ (γ : Sub (cube Ψ) Γ) (g : s [ γ ]I ≡ finish) → u [ γ ,F g ] refl ≡ whole-term [ γ ] refl
  on-second Ψ γ g = sym (split-second {A = A [ γ ]T} {r = r [ γ ]I} {s [ γ ]I} {cong (_[ γ ]I) h} {t [ γ ↑F ] refl} {u [ γ ↑F ] refl}
    {cong (λ v → v [ γ ↑F ↑F ] refl) a} g)

  from-first : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) → r [ γ ]I ≡ finish → of Aᴹ Ψ γ x (whole-term [ γ ] refl)
  from-first Ψ γ x f = carry₀ (λ v _ → of Aᴹ Ψ γ x v) (value tᴹ Ψ (γ ,F f) (onto x f)) (on-first Ψ γ f)

  from-second : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) → s [ γ ]I ≡ finish → of Aᴹ Ψ γ x (whole-term [ γ ] refl)
  from-second Ψ γ x g = carry₀ (λ v _ → of Aᴹ Ψ γ x v) (value uᴹ Ψ (γ ,F g) (onto x g)) (on-second Ψ γ g)

  from : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) → Which (r [ γ ]I) (s [ γ ]I) → of Aᴹ Ψ γ x (whole-term [ γ ] refl)
  from Ψ γ x c = pick c (from-first Ψ γ x) (from-second Ψ γ x)

  -- It does not matter which part a value comes from.
  is-first : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) (c : Which (r [ γ ]I) (s [ γ ]I)) (f : r [ γ ]I ≡ finish) → from Ψ γ x c ≡ from-first Ψ γ x f
  is-first Ψ γ x (by-first _) f = refl
  is-first Ψ γ x (by-second g) f = sym (meet Ψ γ x f g (on-first Ψ γ f) (on-second Ψ γ g))

  is-second : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) (c : Which (r [ γ ]I) (s [ γ ]I)) (g : s [ γ ]I ≡ finish) → from Ψ γ x c ≡ from-second Ψ γ x g
  is-second Ψ γ x (by-first f) g = meet Ψ γ x f g (on-first Ψ γ f) (on-second Ψ γ g)
  is-second Ψ γ x (by-second _) g = refl

  choice : ∀ Ψ (γ : Sub (cube Ψ) Γ) → Which (r [ γ ]I) (s [ γ ]I)
  choice Ψ γ = which Ψ (r [ γ ]I) (s [ γ ]I) (cong (_[ γ ]I) h)

  from-shift : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) (c : Which (r [ γ ]I) (s [ γ ]I)) Φ (ρ : Φ ⇒ Ψ) (c' : Which (r [ γ ∘ ρ ]I) (s [ γ ∘ ρ ]I)) →
    of-shift Aᴹ Ψ γ x (whole-term [ γ ] refl) (from Ψ γ x c) Φ ρ ≡ from Φ (γ ∘ ρ) (x ∣ ρ) c'
  from-shift Ψ γ x (by-first f) Φ ρ c' = trans (carried-shift Aᴹ Ψ γ x (value tᴹ Ψ (γ ,F f) (onto x f)) (on-first Ψ γ f) Φ ρ)
    (trans (cong (λ v → carry₀ (λ v _ → of Aᴹ Φ (γ ∘ ρ) (x ∣ ρ) v) v (on-first Φ (γ ∘ ρ) (cong (_[ ρ ]I) f))) (value-shift tᴹ Ψ (γ ,F f) (onto x f) Φ ρ))
      (sym (is-first Φ (γ ∘ ρ) (x ∣ ρ) c' (cong (_[ ρ ]I) f))))
  from-shift Ψ γ x (by-second g) Φ ρ c' = trans (carried-shift Aᴹ Ψ γ x (value uᴹ Ψ (γ ,F g) (onto x g)) (on-second Ψ γ g) Φ ρ)
    (trans (cong (λ v → carry₀ (λ v _ → of Aᴹ Φ (γ ∘ ρ) (x ∣ ρ) v) v (on-second Φ (γ ∘ ρ) (cong (_[ ρ ]I) g))) (value-shift uᴹ Ψ (γ ,F g) (onto x g) Φ ρ))
      (sym (is-second Φ (γ ∘ ρ) (x ∣ ρ) c' (cong (_[ ρ ]I) g))))

  first-value : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) (f : r [ γ ]I ≡ finish) →
    carry₀ (λ v _ → of Aᴹ Ψ γ x v) (from Ψ γ x (choice Ψ γ)) (sym (on-first Ψ γ f)) ≡ value tᴹ Ψ (γ ,F f) (onto x f)
  first-value Ψ γ x f = trans (cong (λ v → carry₀ (λ v _ → of Aᴹ Ψ γ x v) v (sym (on-first Ψ γ f))) (is-first Ψ γ x (choice Ψ γ) f))
    (there-and-back (of Aᴹ Ψ γ x) (value tᴹ Ψ (γ ,F f) (onto x f)) (on-first Ψ γ f) (sym (on-first Ψ γ f)))

  second-value : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) (g : s [ γ ]I ≡ finish) →
    carry₀ (λ v _ → of Aᴹ Ψ γ x v) (from Ψ γ x (choice Ψ γ)) (sym (on-second Ψ γ g)) ≡ value uᴹ Ψ (γ ,F g) (onto x g)
  second-value Ψ γ x g = trans (cong (λ v → carry₀ (λ v _ → of Aᴹ Ψ γ x v) v (sym (on-second Ψ γ g))) (is-second Ψ γ x (choice Ψ γ) g))
    (there-and-back (of Aᴹ Ψ γ x) (value uᴹ Ψ (γ ,F g) (onto x g)) (on-second Ψ γ g) (sym (on-second Ψ γ g)))

  wholeᶜ : Tmᴹ Γᴹ Aᴹ whole-term
  value wholeᶜ Ψ γ x = from Ψ γ x (choice Ψ γ)
  value-shift wholeᶜ Ψ γ x Φ ρ = from-shift Ψ γ x (choice Ψ γ) Φ ρ (choice Φ (γ ∘ ρ))

module _ {Γ : Con} {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {Aᴹ : Tyᴹ Γᴹ i A} {r s : Int Γ}
  {t : Tm (Γ ▷F r) (A [ pF ]T)} {u : Tm (Γ ▷F s) (A [ pF ]T)} {tᴹ : Tmᴹ (faceᶜ Γᴹ r) (Aᴹ [ outᶜ ]ᶜ) t} {uᴹ : Tmᴹ (faceᶜ Γᴹ s) (Aᴹ [ outᶜ ]ᶜ) u} where

  -- The parts have the same value wherever both are given.
  values-meet : _≡ω_ {A = Σω (Tm (Γ ▷F r ▷F s [ pF ]I) (A [ pF ∘ pF ]T)) (Tmᴹ (faceᶜ (faceᶜ Γᴹ r) (s [ pF ]I)) (Aᴹ [ outᶜ ]ᶜ [ outᶜ ]ᶜ))}
      (_ , pulled {Aᴹ = Aᴹ [ outᶜ ]ᶜ} tᴹ outᶜ) (_ , pulled {Aᴹ = Aᴹ [ outᶜ ]ᶜ} uᴹ (intoᶜ {r = s} (sub (λ Ψ γ x → to outᶜ Ψ (pF ∘ γ) (go outᶜ x)) (λ Ψ γ x → to-move outᶜ Ψ (pF ∘ γ) (go outᶜ x))) on-face)) →
    ∀ Ψ γ (x : Elem Γᴹ Ψ γ) (f : r [ γ ]I ≡ finish) (g : s [ γ ]I ≡ finish) {z} (e : t [ γ ,F f ] refl ≡ z) (e' : u [ γ ,F g ] refl ≡ z) →
    carry₀ (λ v _ → of Aᴹ Ψ γ x v) (value tᴹ Ψ (γ ,F f) (onto x f)) e ≡ carry₀ (λ v _ → of Aᴹ Ψ γ x v) (value uᴹ Ψ (γ ,F g) (onto x g)) e'
  values-meet a Ψ γ x f g e e' = value-of-same {Aᴹ = Aᴹ [ outᶜ ]ᶜ [ outᶜ ]ᶜ} a Ψ (_,F_ {r = s [ pF ]I} (γ ,F f) g) (onto (onto x f) g) e e'

-- A term that is split into itself keeps its value.
same-value : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {Aᴹ : Tyᴹ Γᴹ i A} {r s : Int Γ} (h : r ∪ s ≡ finish) {t : Tm Γ A} (tᴹ : Tmᴹ Γᴹ Aᴹ t) →
  ∀ meet → ∀ Ψ γ (x : Elem Γᴹ Ψ γ) →
  carry₀ (λ v _ → of Aᴹ Ψ γ x v) (value (Parts.wholeᶜ {Aᴹ = Aᴹ} {r} {s} h (pulled {Aᴹ = Aᴹ} tᴹ outᶜ) (pulled {Aᴹ = Aᴹ} tᴹ outᶜ) refl meet) Ψ γ x) (cong (λ v → v [ γ ] refl) (split-same {r = r} {s} h t)) ≡
    value tᴹ Ψ γ x
same-value {Aᴹ = Aᴹ} {r} {s} h {t} tᴹ meet Ψ γ x = by (which Ψ (r [ γ ]I) (s [ γ ]I) (cong (_[ γ ]I) h))
  where
  open Parts {Aᴹ = Aᴹ} {r} {s} h (pulled {Aᴹ = Aᴹ} tᴹ outᶜ) (pulled {Aᴹ = Aᴹ} tᴹ outᶜ) refl meet
  back : whole-term [ γ ] refl ≡ t [ γ ] refl
  back = cong (λ v → v [ γ ] refl) (split-same {r = r} {s} h t)
  by : (c : Which (r [ γ ]I) (s [ γ ]I)) → carry₀ (λ v _ → of Aᴹ Ψ γ x v) (from Ψ γ x c) back ≡ value tᴹ Ψ γ x
  by (by-first f) = there-and-back (of Aᴹ Ψ γ x) (value tᴹ Ψ γ x) (on-first Ψ γ f) back
  by (by-second g) = there-and-back (of Aᴹ Ψ γ x) (value tᴹ Ψ γ x) (on-second Ψ γ g) back

faces : Faces
faces = record
  { _▷Fᴹ_ = λ {r = r} Γᴹ _ → faceᶜ Γᴹ r
  ; pFᴹ = outᶜ
  ; on-faceᴹ = same-place on-face
  ; _,Fᴹ_ = λ σᴹ e → intoᶜ σᴹ (fstω e)
  ; ,F∘ᴹ = λ _ _ → refl
  ; pF∘ᴹ = λ _ → refl
  ; pqFᴹ = λ _ → sub-equal _ _ λ Ψ γ x → face-equal x
  ; pqF∘ᴹ = λ {σᴹ = σᴹ} _ → sub-equal _ _ λ Ψ γ x → face-equal (go σᴹ x)
  ; splitᴹ = λ {r = r} {s} {Aᴹ = Aᴹ} h tᴹ uᴹ m c d a e → retype {Aᴹ = Aᴹ} e (Parts.wholeᶜ {Aᴹ = Aᴹ} {r} {s} (fstω h) tᴹ uᴹ (fstω a) (values-meet {Aᴹ = Aᴹ} {r} {s} {tᴹ = tᴹ} {uᴹ} a))
  ; split[]ᴹ = λ { h tᴹ uᴹ m c d a refl refl h' k l v w m' c' d' a' e'' → refl }
  ; split-firstᴹ = λ { {A = A} {r = r} {s} {t} {u} {Aᴹ = Aᴹ} h tᴹ uᴹ m c d a refl f e' → same-term {Aᴹ = Aᴹ} (split-first {A = A} {r = r} {s} {fstω h} {t} {u} {fstω a} (fstω f)) λ Ψ γ x →
      Parts.first-value {Aᴹ = Aᴹ} {r} {s} (fstω h) tᴹ uᴹ (fstω a) (values-meet {Aᴹ = Aᴹ} {r} {s} {tᴹ = tᴹ} {uᴹ} a) Ψ γ x (cong (_[ γ ]I) (fstω f)) }
  ; split-secondᴹ = λ { {A = A} {r = r} {s} {t} {u} {Aᴹ = Aᴹ} h tᴹ uᴹ m c d a refl f e' → same-term {Aᴹ = Aᴹ} (split-second {A = A} {r = r} {s} {fstω h} {t} {u} {fstω a} (fstω f)) λ Ψ γ x →
      Parts.second-value {Aᴹ = Aᴹ} {r} {s} (fstω h) tᴹ uᴹ (fstω a) (values-meet {Aᴹ = Aᴹ} {r} {s} {tᴹ = tᴹ} {uᴹ} a) Ψ γ x (cong (_[ γ ]I) (fstω f)) }
  ; split-sameᴹ = λ {r = r} {s} {t} {Aᴹ} h tᴹ m c d a → same-term {Aᴹ = Aᴹ} (split-same {r = r} {s} (fstω h) t)
      (same-value {Aᴹ = Aᴹ} {r} {s} (fstω h) tᴹ (values-meet {Aᴹ = Aᴹ} {r} {s} {tᴹ = pulled {Aᴹ = Aᴹ} tᴹ outᶜ} {pulled {Aᴹ = Aᴹ} tᴹ outᶜ} a))
  ; absurdᴹ = λ e Aᴹ → tm (λ Ψ γ x → nothing (ends-apart Ψ (cong (_[ γ ]I) (fstω e)))) (λ Ψ γ x Φ ρ → impossible (ends-apart Ψ (cong (_[ γ ]I) (fstω e))))
  ; absurd-anyᴹ = λ {t = t} {Aᴹ = Aᴹ} e tᴹ → same-term {Aᴹ = Aᴹ} (absurd-any (fstω e) t) (λ Ψ γ x → impossible (ends-apart Ψ (cong (_[ γ ]I) (fstω e))))
  }
  where
  impossible : ∀ {ℓ} {P : Prop ℓ} → ⊥ᵖ → P
  impossible ()
