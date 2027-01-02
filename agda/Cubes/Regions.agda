module Cubes.Regions (Variables : Prop) where

open import Agda.Builtin.Bool public using (Bool; true; false)
open import Equality
open import Syntax.Contexts
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Cubes.Decisions Variables using (⊥ᵖ)

infixr 6 _or_
_or_ : Bool → Bool → Bool
true or b = true
false or b = b

-- Whether something is the case
data Whether (b : Bool) : Set where
  it-is : b ≡ true → Whether b
  it-is-not : (b ≡ true → ⊥ᵖ) → Whether b

whether : (b : Bool) → Whether b
whether true = it-is refl
whether false = it-is-not λ ()

first-or : ∀ {a b} → a ≡ true → a or b ≡ true
first-or refl = refl

second-or : ∀ {a b} → b ≡ true → a or b ≡ true
second-or {true} e = refl
second-or {false} e = e

-- The places at which something is known: some of the elements of a context, and with each of them everything it becomes.
-- Those that reach a face are an example.
record Regionᶜ (Γᴹ : Conᴹ Γ) : Setω where
  constructor regionᶜ
  field
    inside : ∀ Ψ (γ : Sub (cube Ψ) Γ) → Elem Γᴹ Ψ γ → Bool
    inside-stays : ∀ Ψ γ x → inside Ψ γ x ≡ true → ∀ Φ (ρ : Φ ⇒ Ψ) → inside Φ (γ ∘ ρ) (x ∣ ρ) ≡ true
open Regionᶜ public

_[_]ᴿᶜ : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} → Regionᶜ Γᴹ → {σ : Sub Δ Γ} → Subᴹ Δᴹ Γᴹ σ → Regionᶜ Δᴹ
inside (_[_]ᴿᶜ K {σ} σᴹ) Ψ γ x = inside K Ψ (σ ∘ γ) (go σᴹ x)
inside-stays (_[_]ᴿᶜ K {σ} σᴹ) Ψ γ x = inside-stays K Ψ (σ ∘ γ) (go σᴹ x)

-- Everything is inside.
Everywhereᶜ : {Γᴹ : Conᴹ Γ} → Regionᶜ Γᴹ → Propω
Everywhereᶜ {Γᴹ = Γᴹ} K = ∀ Ψ γ (x : Elem Γᴹ Ψ γ) → inside K Ψ γ x ≡ true

-- The elements of a context that are inside. As a context of the language, it is the same one.
record Inner (Γᴹ : Conᴹ Γ) (K : Regionᶜ Γᴹ) (Ψ : Cube) (γ : Sub (cube Ψ) Γ) : Setω where
  constructor inner
  field
    element : Elem Γᴹ Ψ γ
    is-inside : inside K Ψ γ element ≡ true
open Inner public

withinᶜ : (Γᴹ : Conᴹ Γ) → Regionᶜ Γᴹ → Conᴹ Γ
on (withinᶜ Γᴹ K) Ψ γ = Inner Γᴹ K Ψ γ
move (withinᶜ Γᴹ K) Ψ γ x Φ ρ = inner (element x ∣ ρ) (inside-stays K Ψ γ (element x) (is-inside x) Φ ρ)

leaveᶜ : {Γᴹ : Conᴹ Γ} {K : Regionᶜ Γᴹ} → Subᴹ (withinᶜ Γᴹ K) Γᴹ id
to leaveᶜ Ψ γ x = at (element (at x Ψ id)) Ψ id
to-move leaveᶜ Ψ γ x Φ ρ = transω (at-move (element (at x Ψ id)) Ψ id Φ ρ) (congω (λ z → at (element z) Φ id) (at-move x Ψ id Φ ρ))

enterᶜ : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {K : Regionᶜ Γᴹ} {σ : Sub Δ Γ} (σᴹ : Subᴹ Δᴹ Γᴹ σ) → Everywhereᶜ (K [ σᴹ ]ᴿᶜ) → Subᴹ Δᴹ (withinᶜ Γᴹ K) σ
to (enterᶜ σᴹ e) Ψ γ x = inner (go σᴹ x) (e Ψ γ x)
to-move (enterᶜ σᴹ e) Ψ γ x Φ ρ = refl

inner-equal : {Γᴹ : Conᴹ Γ} {K : Regionᶜ Γᴹ} {Ψ : Cube} {γ : Sub (cube Ψ) Γ} {x y : Inner Γᴹ K Ψ γ} → element x ≡ω element y → x ≡ω y
inner-equal refl = refl

left-element : {Γᴹ : Conᴹ Γ} {K : Regionᶜ Γᴹ} {Ψ : Cube} {γ : Sub (cube Ψ) Γ} (x : Elem (withinᶜ Γᴹ K) Ψ γ) → go (leaveᶜ {K = K}) x ≡ω element (at x Ψ id)
left-element {Ψ = Ψ} x = elem-equal _ _ λ Φ ρ → symω (congω (λ z → at (element z) Φ id) (at-move x Ψ id Φ ρ))

left-inside : {Γᴹ : Conᴹ Γ} {K : Regionᶜ Γᴹ} → Everywhereᶜ (K [ leaveᶜ {K = K} ]ᴿᶜ)
left-inside {Γᴹ = Γᴹ} {K} Ψ γ x = seen (symω (left-element {K = K} x)) (is-inside (at x Ψ id))
  where
  seen : ∀ {y z : Elem Γᴹ Ψ γ} → y ≡ω z → inside K Ψ γ y ≡ true → inside K Ψ γ z ≡ true
  seen refl e = e

-- An element that is inside
into-region : {Γᴹ : Conᴹ Γ} {K : Regionᶜ Γᴹ} {Ψ : Cube} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) → inside K Ψ γ x ≡ true → Elem (withinᶜ Γᴹ K) Ψ γ
at (into-region {K = K} {Ψ} {γ} x e) Φ ρ = inner (x ∣ ρ) (inside-stays K Ψ γ x e Φ ρ)
at-move (into-region x e) Φ ρ Φ' ρ' = refl

-- The same over one cube, where every replacement is an element
record Region (Ψ : Cube) : Set where
  constructor region
  field
    covers : ∀ Φ → Φ ⇒ Ψ → Bool
    covers-stays : ∀ Φ ρ → covers Φ ρ ≡ true → ∀ Φ' (δ : Φ' ⇒ Φ) → covers Φ' (ρ ∘ δ) ≡ true
open Region public

infixl 40 _∣ʳ_
_∣ʳ_ : {Ψ Φ : Cube} → Region Ψ → Φ ⇒ Ψ → Region Φ
K ∣ʳ ρ = region (λ Φ' ρ' → covers K Φ' (ρ ∘ ρ')) (λ Φ' ρ' → covers-stays K Φ' (ρ ∘ ρ'))

nowhere : {Ψ : Cube} → Region Ψ
nowhere = region (λ _ _ → false) (λ _ _ ())
