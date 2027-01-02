module Valued.Regions (Variables : Prop) where

open import Agda.Primitive using (Propω)
open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Cubes.KanArrows Variables using (yo; yo-self)
open import Cubes.Regions Variables public using (Bool; true; false; _or_; Whether; it-is; it-is-not; whether; first-or; second-or)
open import Cubes.Regions Variables hiding (Bool; true; false; _or_; Whether; it-is; it-is-not; whether; first-or; second-or)
open import Valued.Contexts Variables
open import Valued.Cubes Variables

infixl 5 _▷Rᵛ_ _,Rᵛ_
infixl 40 _[_]ᴿ

-- The places at which something is known. As a context of the language, a context with a region is the context without it.
opaque
  unfolding pᵛ

  Regionᵛ : Conᵛ → Setω
  Regionᵛ Γ = Regionᶜ (Whole-con.val Γ)

  _[_]ᴿ : Regionᵛ Γᵛ → Subᵛ Δᵛ Γᵛ → Regionᵛ Δᵛ
  K [ σ ]ᴿ = K [ Whole-sub.val σ ]ᴿᶜ

  Everywhere : Regionᵛ Γᵛ → Propω
  Everywhere K = Everywhereᶜ K

  _▷Rᵛ_ : (Γ : Conᵛ) → Regionᵛ Γ → Conᵛ
  Γ ▷Rᵛ K = both (Whole-con.syn Γ) (withinᶜ (Whole-con.val Γ) K)

  syn-▷R : {K : Regionᵛ Γᵛ} → ⌊ Γᵛ ▷Rᵛ K ⌋ ≡ ⌊ Γᵛ ⌋
  syn-▷R = refl
  [id]ᴿ : {K : Regionᵛ Γᵛ} → K [ idᵛ ]ᴿ ≡ω K
  [id]ᴿ = refl
  [∘]ᴿ : {K : Regionᵛ Γᵛ} {σ : Subᵛ Δᵛ Γᵛ} {δ : Subᵛ Θᵛ Δᵛ} → K [ σ ]ᴿ [ δ ]ᴿ ≡ω K [ σ ∘ᵛ δ ]ᴿ
  [∘]ᴿ = refl
{-# REWRITE syn-▷R [id]ᴿ [∘]ᴿ #-}

opaque
  unfolding _▷Rᵛ_

  everywhere-at : {K : Regionᵛ Γᵛ} → Everywhere K → (σ : Subᵛ Δᵛ Γᵛ) → Everywhere (K [ σ ]ᴿ)
  everywhere-at e σ Ψ γ x = e Ψ _ _

  pRᵛ : {K : Regionᵛ Γᵛ} → Subᵛ (Γᵛ ▷Rᵛ K) Γᵛ
  pRᵛ {K = K} = both id (leaveᶜ {K = K})

  _,Rᵛ_ : {K : Regionᵛ Γᵛ} (σ : Subᵛ Δᵛ Γᵛ) → Everywhere (K [ σ ]ᴿ) → Subᵛ Δᵛ (Γᵛ ▷Rᵛ K)
  _,Rᵛ_ {K = K} σ e = both (Whole-sub.syn σ) (enterᶜ {K = K} (Whole-sub.val σ) e)

  syn-pR : {K : Regionᵛ Γᵛ} → ⌊ pRᵛ {K = K} ⌋ˢ ≡ id
  syn-pR = refl
  syn-,R : {K : Regionᵛ Γᵛ} {σ : Subᵛ Δᵛ Γᵛ} {e : Everywhere (K [ σ ]ᴿ)} → ⌊ _,Rᵛ_ {K = K} σ e ⌋ˢ ≡ ⌊ σ ⌋ˢ
  syn-,R = refl
{-# REWRITE syn-pR syn-,R #-}

opaque
  unfolding pRᵛ

  in-region : {K : Regionᵛ Γᵛ} → Everywhere (K [ pRᵛ {K = K} ]ᴿ)
  in-region {K = K} = left-inside {K = K}

  ,R∘ᵛ : {K : Regionᵛ Γᵛ} {σ : Subᵛ Δᵛ Γᵛ} {e : Everywhere (K [ σ ]ᴿ)} {δ : Subᵛ Θᵛ Δᵛ} → _,Rᵛ_ {K = K} σ e ∘ᵛ δ ≡ω _,Rᵛ_ {K = K} (σ ∘ᵛ δ) (everywhere-at {K = K [ σ ]ᴿ} e δ)
  ,R∘ᵛ = refl
  pR∘ᵛ : {K : Regionᵛ Γᵛ} {σ : Subᵛ Δᵛ Γᵛ} {e : Everywhere (K [ σ ]ᴿ)} → pRᵛ {K = K} ∘ᵛ (_,Rᵛ_ {K = K} σ e) ≡ω σ
  pR∘ᵛ = refl
  pqR∘ᵛ : {K : Regionᵛ Γᵛ} {σ : Subᵛ Δᵛ (Γᵛ ▷Rᵛ K)} {e : Everywhere (K [ pRᵛ {K = K} ∘ᵛ σ ]ᴿ)} → _,Rᵛ_ {K = K} (pRᵛ {K = K} ∘ᵛ σ) e ≡ω σ
  pqR∘ᵛ {K = K} {σ} = whole-sub (sub-equal _ _ λ Ψ γ x → inner-equal {K = K} (left-element {K = K} (go (Whole-sub.val σ) x)))
    where
    whole-sub : ∀ {Δ Γ σ} {f g : Subᴹ (Whole-con.val Δ) (Whole-con.val Γ) σ} → f ≡ω g → _≡ω_ {A = Whole-sub Δ Γ} (both σ f) (both σ g)
    whole-sub refl = refl
{-# REWRITE ,R∘ᵛ pR∘ᵛ pqR∘ᵛ #-}

pqRᵛ : {K : Regionᵛ Γᵛ} {e : Everywhere (K [ pRᵛ {K = K} ]ᴿ)} → _,Rᵛ_ {K = K} (pRᵛ {K = K}) e ≡ω idᵛ
pqRᵛ {K = K} {e} = pqR∘ᵛ {K = K} {σ = idᵛ} {e}
{-# REWRITE pqRᵛ #-}

_↑Rᵛ : {K : Regionᵛ Γᵛ} (σ : Subᵛ Δᵛ Γᵛ) → Subᵛ (Δᵛ ▷Rᵛ K [ σ ]ᴿ) (Γᵛ ▷Rᵛ K)
_↑Rᵛ {K = K} σ = _,Rᵛ_ {K = K} (σ ∘ᵛ pRᵛ {K = K [ σ ]ᴿ}) (in-region {K = K [ σ ]ᴿ})

-- Two regions together
opaque
  unfolding pRᵛ

  infixr 6 _∪ᴿ_
  _∪ᴿ_ : Regionᵛ Γᵛ → Regionᵛ Γᵛ → Regionᵛ Γᵛ
  K ∪ᴿ L = regionᶜ (λ Ψ γ x → inside K Ψ γ x or inside L Ψ γ x) λ Ψ γ x e Φ ρ → stays (inside K Ψ γ x) refl e Φ ρ
    where
    stays : ∀ {Ψ γ x} (b : Bool) → inside K Ψ γ x ≡ b → b or inside L Ψ γ x ≡ true → ∀ Φ (ρ : Φ ⇒ Ψ) → inside K Φ (γ ∘ ρ) (x ∣ ρ) or inside L Φ (γ ∘ ρ) (x ∣ ρ) ≡ true
    stays {Ψ} {γ} {x} true k e Φ ρ = first-or (inside-stays K Ψ γ x k Φ ρ)
    stays {Ψ} {γ} {x} false k e Φ ρ = second-or {inside K Φ (γ ∘ ρ) (x ∣ ρ)} (inside-stays L Ψ γ x e Φ ρ)

  ∪[]ᴿ : {K L : Regionᵛ Γᵛ} {σ : Subᵛ Δᵛ Γᵛ} → (K ∪ᴿ L) [ σ ]ᴿ ≡ω K [ σ ]ᴿ ∪ᴿ L [ σ ]ᴿ
  ∪[]ᴿ = refl

  everywhere-first : {K L : Regionᵛ Γᵛ} → Everywhere K → Everywhere (K ∪ᴿ L)
  everywhere-first e Ψ γ x = first-or (e Ψ γ x)
  everywhere-second : {K L : Regionᵛ Γᵛ} → Everywhere L → Everywhere (K ∪ᴿ L)
  everywhere-second {K = K} e Ψ γ x = second-or {inside K Ψ γ x} (e Ψ γ x)
{-# REWRITE ∪[]ᴿ #-}

-- A region of a cube holds a replacement, and then everything it becomes.
opaque
  unfolding yoᵛ onᵛ _▷Rᵛ_

  inside? : Regionᵛ (yoᵛ Ψ) → Bool
  inside? {Ψ = Ψ} K = inside K Ψ id (yo-self id)

  everywhere : {K : Regionᵛ (yoᵛ Ψ)} → inside? K ≡ true → Everywhere K
  everywhere {Ψ = Ψ} {K} e Φ ρ x = inside-stays K Ψ id (yo-self id) e Φ ρ

  here-inside : {K : Regionᵛ (yoᵛ Ψ)} → Everywhere K → inside? K ≡ true
  here-inside {Ψ = Ψ} e = e Ψ id (yo-self id)

-- A region that is given over one cube
opaque
  unfolding inside?

  regionᵛ : Region Ψ → Regionᵛ (yoᵛ Ψ)
  regionᵛ R = regionᶜ (λ Φ ρ _ → covers R Φ ρ) (λ Φ ρ _ → covers-stays R Φ ρ)

  region-at : {R : Region Ψ} {δ : Φ ⇒ Ψ} → regionᵛ R [ onᵛ δ ]ᴿ ≡ω regionᵛ (R ∣ʳ δ)
  region-at = refl
  inside-region : {R : Region Ψ} → inside? (regionᵛ R) ≡ covers R Ψ id
  inside-region = refl
{-# REWRITE region-at inside-region #-}

inside-moved : {K : Regionᵛ (yoᵛ Ψ)} → inside? K ≡ true → (δ : Φ ⇒ Ψ) → inside? (K [ onᵛ δ ]ᴿ) ≡ true
inside-moved {K = K} e δ = here-inside {K = K [ onᵛ δ ]ᴿ} (everywhere-at {K = K} (everywhere {K = K} e) (onᵛ δ))

opaque
  unfolding inside? _∪ᴿ_

  inside-∪ : {K L : Regionᵛ (yoᵛ Ψ)} → inside? (K ∪ᴿ L) ≡ inside? K or inside? L
  inside-∪ = refl
{-# REWRITE inside-∪ #-}
