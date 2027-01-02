module Valued.PartlyKnown (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Cubes.Base Variables hiding (says)
open import Valued.Contexts Variables
open import Valued.Regions Variables
open import Valued.Moves Variables
open import Valued.Cubes Variables
open import Valued.Described Variables
open import Cubes.Impossible Variables

-- A type of the language that is known only in a region
record Partlyᵛ (Γ : Conᵛ) (i : Nat) : Setω where
  constructor partlyᵛ
  field
    allowed : Variables
    where-known : Regionᵛ Γ
    known-there : Kan (Γ ▷Rᵛ where-known) i
open Partlyᵛ public

-- As a type of the language, it is a type in the whole context.
whole : Partlyᵛ Γᵛ i → Ty ⌊ Γᵛ ⌋ i
whole P = ⌊ type-of (known-there P) ⌋ᵀ

infixl 40 _[_]ᴾᵛ
_[_]ᴾᵛ : Partlyᵛ Γᵛ i → Subᵛ Δᵛ Γᵛ → Partlyᵛ Δᵛ i
P [ σ ]ᴾᵛ = partlyᵛ (allowed P) (where-known P [ σ ]ᴿ) (known-there P [ _↑Rᵛ {K = where-known P} σ ]ᴷᵛ)

-- Whether the type is known at a cube
Known-at : Partlyᵛ (yoᵛ Ψ) i → Prop
Known-at P = inside? (where-known P) ≡ true

Known? : Partlyᵛ (yoᵛ Ψ) i → Set
Known? P = Whether (inside? (where-known P))

known? : (P : Partlyᵛ (yoᵛ Ψ) i) → Known? P
known? P = whether (inside? (where-known P))

still-known : (P : Partlyᵛ (yoᵛ Ψ) i) → Known-at P → (δ : Φ ⇒ Ψ) → Known-at (P [ onᵛ δ ]ᴾᵛ)
still-known P f δ = inside-moved {K = where-known P} f δ

-- The type that is known, in a context that stays in the region
known-of : (P : Partlyᵛ Γᵛ i) → Everywhere (where-known P) → Kan Γᵛ i
known-of P f = known-there P [ _,Rᵛ_ {K = where-known P} idᵛ f ]ᴷᵛ

known-here : (P : Partlyᵛ (yoᵛ Ψ) i) → Known-at P → Kan (yoᵛ Ψ) i
known-here P f = known-of P (everywhere {K = where-known P} f)

module _ {Ψ : Cube} (P : Partlyᵛ (yoᵛ Ψ) i) where
  known-at : (ρ : Φ ⇒ Ψ) → Known-at (P [ onᵛ ρ ]ᴾᵛ) → Kan (yoᵛ Φ) i
  known-at ρ f = known-here (P [ onᵛ ρ ]ᴾᵛ) f

  -- Outside the region, an element has a value wherever the region is reached.
  record Values-there (t : Tm (cube Ψ) (whole P)) : Set (lev i) where
    constructor values-there
    field
      value-there : ∀ Φ (ρ : Φ ⇒ Ψ) (f : Known-at (P [ onᵛ ρ ]ᴾᵛ)) → Holdsᵛ (type-of (known-at ρ f)) (t [ ρ ] refl)
      shift-there : ∀ Φ (ρ : Φ ⇒ Ψ) (f : Known-at (P [ onᵛ ρ ]ᴾᵛ)) Φ' (δ : Φ' ⇒ Φ) →
        shiftᵛ (type-of (known-at ρ f)) (t [ ρ ] refl) (value-there Φ ρ f) δ ≡ value-there Φ' (ρ ∘ δ) (still-known (P [ onᵛ ρ ]ᴾᵛ) f δ)
  open Values-there public

  values-equal : {t : Tm (cube Ψ) (whole P)} (v w : Values-there t) → (∀ Φ (ρ : Φ ⇒ Ψ) (f : Known-at (P [ onᵛ ρ ]ᴾᵛ)) → value-there v Φ ρ f ≡ value-there w Φ ρ f) → v ≡ w
  values-equal {t} v w h = build (pointwise λ Φ → pointwise λ ρ → on-proofs λ f → h Φ ρ f)
    where
    build : ∀ {x x'} → x ≡ x' → ∀ {a a'} → values-there {t} x a ≡ values-there x' a'
    build refl = refl

-- What a value is, once it is found out whether the type is known
Value-of : (P : Partlyᵛ (yoᵛ Ψ) i) → Known? P → Tm (cube Ψ) (whole P) → Set (lev i)
Value-of P (it-is f) t = Holdsᵛ (type-of (known-here P f)) t
Value-of P (it-is-not n) t = Values-there P t

shift-of : (P : Partlyᵛ (yoᵛ Ψ) i) (d : Known? P) (t : Tm (cube Ψ) (whole P)) → Value-of P d t → (δ : Φ ⇒ Ψ) (d' : Known? (P [ onᵛ δ ]ᴾᵛ)) → Value-of (P [ onᵛ δ ]ᴾᵛ) d' (t [ δ ] refl)
shift-of P (it-is f) t v δ (it-is f') = shiftᵛ (type-of (known-here P f)) t v δ
shift-of P (it-is f) t v δ (it-is-not n) = nothing-from (n (still-known P f δ))
shift-of P (it-is-not n) t v δ (it-is f') = value-there v _ δ f'
shift-of P (it-is-not n) t v δ (it-is-not n') = values-there (λ Φ' ρ f → value-there v Φ' (δ ∘ ρ) f) (λ Φ' ρ f Φ'' ρ' → shift-there v Φ' (δ ∘ ρ) f Φ'' ρ')

shift-of-id : (P : Partlyᵛ (yoᵛ Ψ) i) (d : Known? P) (t : Tm (cube Ψ) (whole P)) (v : Value-of P d t) → shift-of P d t v id d ≡ v
shift-of-id P (it-is f) t v = shift-idᵛ (type-of (known-here P f)) t v
shift-of-id P (it-is-not n) t v = refl

shift-of-∘ : (P : Partlyᵛ (yoᵛ Ψ) i) (d : Known? P) (t : Tm (cube Ψ) (whole P)) (v : Value-of P d t) (δ : Φ ⇒ Ψ) (d' : Known? (P [ onᵛ δ ]ᴾᵛ)) (δ' : Φ' ⇒ Φ) (d'' : Known? (P [ onᵛ (δ ∘ δ') ]ᴾᵛ)) →
  shift-of (P [ onᵛ δ ]ᴾᵛ) d' (t [ δ ] refl) (shift-of P d t v δ d') δ' d'' ≡ shift-of P d t v (δ ∘ δ') d''
shift-of-∘ P (it-is f) t v δ (it-is f') δ' (it-is f'') = shift-∘ᵛ (type-of (known-here P f)) t v δ δ'
shift-of-∘ P (it-is f) t v δ (it-is f') δ' (it-is-not n'') = nothing-equal (n'' (still-known (P [ onᵛ δ ]ᴾᵛ) f' δ'))
shift-of-∘ P (it-is f) t v δ (it-is-not n') δ' d'' = nothing-equal (n' (still-known P f δ))
shift-of-∘ P (it-is-not n) t v δ (it-is f') δ' (it-is f'') = shift-there v _ δ f' _ δ'
shift-of-∘ P (it-is-not n) t v δ (it-is f') δ' (it-is-not n'') = nothing-equal (n'' (still-known (P [ onᵛ δ ]ᴾᵛ) f' δ'))
shift-of-∘ P (it-is-not n) t v δ (it-is-not n') δ' (it-is f'') = refl
shift-of-∘ P (it-is-not n) t v δ (it-is-not n') δ' (it-is-not n'') = refl

opaque
  Unknownᵛ : Partlyᵛ Γᵛ i → Tyᵛ Γᵛ i
  Unknownᵛ P = describe (described (whole P)
    (λ Ψ σ → Value-of (P [ σ ]ᴾᵛ) (known? (P [ σ ]ᴾᵛ)))
    (λ Ψ σ t v Φ δ → shift-of (P [ σ ]ᴾᵛ) (known? (P [ σ ]ᴾᵛ)) t v δ (known? (P [ σ ∘ᵛ onᵛ δ ]ᴾᵛ)))
    (λ Ψ σ → shift-of-id (P [ σ ]ᴾᵛ) (known? (P [ σ ]ᴾᵛ)))
    (λ Ψ σ t v Φ δ Φ' δ' → shift-of-∘ (P [ σ ]ᴾᵛ) (known? (P [ σ ]ᴾᵛ)) t v δ (known? (P [ σ ∘ᵛ onᵛ δ ]ᴾᵛ)) δ' (known? (P [ σ ∘ᵛ onᵛ (δ ∘ δ') ]ᴾᵛ))))

  syn-Unknown : {P : Partlyᵛ Γᵛ i} → ⌊ Unknownᵛ P ⌋ᵀ ≡ ⌊ type-of (known-there P) ⌋ᵀ
  syn-Unknown = refl
  Unknown[]ᵛ : {P : Partlyᵛ Γᵛ i} {σ : Subᵛ Δᵛ Γᵛ} → Unknownᵛ P [ σ ]ᵛᵀ ≡ω Unknownᵛ (P [ σ ]ᴾᵛ)
  Unknown[]ᵛ = refl
{-# REWRITE syn-Unknown Unknown[]ᵛ #-}

-- Where the region is reached, the values are those of the type that is known there.
reached-value : (P : Partlyᵛ (yoᵛ Ψ) i) (f : Known-at P) (d : Known? P) (t : Tm (cube Ψ) (whole P)) → Value-of P d t ≡ Holdsᵛ (type-of (known-here P f)) t
reached-value P f (it-is f') t = refl
reached-value P f (it-is-not n) t = nothing-equal (n f)

reached-shift : (P : Partlyᵛ (yoᵛ Ψ) i) (f : Known-at P) (d : Known? P) (t : Tm (cube Ψ) (whole P)) (v : Value-of P d t) (δ : Φ ⇒ Ψ) (d' : Known? (P [ onᵛ δ ]ᴾᵛ)) →
  carry₀ (λ X _ → X) (shift-of P d t v δ d') (reached-value (P [ onᵛ δ ]ᴾᵛ) (still-known P f δ) d' (t [ δ ] refl)) ≡ shiftᵛ (type-of (known-here P f)) t (carry₀ (λ X _ → X) v (reached-value P f d t)) δ
reached-shift P f (it-is f') t v δ (it-is f'') = refl
reached-shift P f (it-is f') t v δ (it-is-not n) = nothing-equal (n (still-known P f δ))
reached-shift P f (it-is-not n) t v δ d' = nothing-equal (n f)

at-cube : (P : Partlyᵛ Γᵛ i) → Everywhere (where-known P) → (σ : Subᵛ (yoᵛ Ψ) Γᵛ) → Known-at (P [ σ ]ᴾᵛ)
at-cube P f σ = here-inside {K = where-known P [ σ ]ᴿ} (everywhere-at {K = where-known P} f σ)

opaque
  unfolding Unknownᵛ

  Unknown-reachedᵛ : (P : Partlyᵛ Γᵛ i) (f : Everywhere (where-known P)) → Unknownᵛ P ≡ω type-of (known-of P f)
  Unknown-reachedᵛ P f = transω (describe-same refl
      (λ Ψ σ → Value-of (P [ σ ]ᴾᵛ) (known? (P [ σ ]ᴾᵛ))) (λ Ψ σ → Holdsᵛ (type-of (known-of P f) [ σ ]ᵛᵀ))
      (λ Ψ σ t v Φ δ → shift-of (P [ σ ]ᴾᵛ) (known? (P [ σ ]ᴾᵛ)) t v δ (known? (P [ σ ∘ᵛ onᵛ δ ]ᴾᵛ))) (λ Ψ σ t v Φ δ → shiftᵛ (type-of (known-of P f) [ σ ]ᵛᵀ) t v δ)
      (λ Ψ σ t → reached-value (P [ σ ]ᴾᵛ) (at-cube P f σ) (known? (P [ σ ]ᴾᵛ)) t)
      (λ Ψ σ t v Φ δ → reached-shift (P [ σ ]ᴾᵛ) (at-cube P f σ) (known? (P [ σ ]ᴾᵛ)) t v δ (known? (P [ σ ∘ᵛ onᵛ δ ]ᴾᵛ))))
    (symω (described-again {A = type-of (known-of P f)}))
