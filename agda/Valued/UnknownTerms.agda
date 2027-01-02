module Valued.UnknownTerms (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Cubes.Base Variables hiding (says)
open import Valued.Contexts Variables
open import Valued.Regions Variables
open import Valued.Moves Variables
open import Valued.Cubes Variables
open import Valued.Terms Variables
open import Cubes.Impossible Variables
open import Valued.PartlyKnown Variables

-- The values of a term of the type that is known there
module _ (P : Partlyᵛ (yoᵛ Ψ) i) (u : Tmᵛ (yoᵛ Ψ ▷Rᵛ where-known P) (type-of (known-there P))) where
  placed : (ρ : Φ ⇒ Ψ) (f : Known-at (P [ onᵛ ρ ]ᴾᵛ)) → Tmᵛ (yoᵛ Φ) (type-of (known-at P ρ f))
  placed ρ f = u [ _,Rᵛ_ {K = where-known P} (onᵛ ρ) (everywhere {K = where-known P [ onᵛ ρ ]ᴿ} f) ]ᵛ refl

  placed-value : (ρ : Φ ⇒ Ψ) (f : Known-at (P [ onᵛ ρ ]ᴾᵛ)) → Holdsᵛ (type-of (known-at P ρ f)) (⌊ u ⌋ᵗ [ ρ ] refl)
  placed-value ρ f = atᵛ (type-of (known-at P ρ f)) (placed ρ f)

  placed-shift : (ρ : Φ ⇒ Ψ) (f : Known-at (P [ onᵛ ρ ]ᴾᵛ)) (δ : Φ' ⇒ Φ) → shiftᵛ (type-of (known-at P ρ f)) (⌊ u ⌋ᵗ [ ρ ] refl) (placed-value ρ f) δ ≡ placed-value (ρ ∘ δ) (still-known (P [ onᵛ ρ ]ᴾᵛ) f δ)
  placed-shift ρ f δ = at-shift (placed ρ f) δ

  unknown-value : (d : Known? P) → Value-of P d ⌊ u ⌋ᵗ
  unknown-value (it-is f) = placed-value id f
  unknown-value (it-is-not n) = values-there (λ Φ ρ f → placed-value ρ f) (λ Φ ρ f Φ' δ → placed-shift ρ f δ)

  unknown-there : (f : Known-at P) (d : Known? P) → carry₀ (λ X _ → X) (unknown-value d) (reached-value P f d ⌊ u ⌋ᵗ) ≡ placed-value id f
  unknown-there f (it-is f') = refl
  unknown-there f (it-is-not n) = nothing-equal (n f)

unknown-shift : (P : Partlyᵛ (yoᵛ Ψ) i) (u : Tmᵛ (yoᵛ Ψ ▷Rᵛ where-known P) (type-of (known-there P))) (δ : Φ ⇒ Ψ) (d : Known? P) (d' : Known? (P [ onᵛ δ ]ᴾᵛ)) →
  shift-of P d ⌊ u ⌋ᵗ (unknown-value P u d) δ d' ≡ unknown-value (P [ onᵛ δ ]ᴾᵛ) (u [ _↑Rᵛ {K = where-known P} (onᵛ {yoᵛ Φ} δ) ]ᵛ refl) d'
unknown-shift P u δ (it-is f) (it-is f') = placed-shift P u id f δ
unknown-shift P u δ (it-is f) (it-is-not n) = nothing-equal (n (still-known P f δ))
unknown-shift P u δ (it-is-not n) (it-is f') = refl
unknown-shift P u δ (it-is-not n) (it-is-not n') = refl

module _ (P : Partlyᵛ Γᵛ i) (u : Tmᵛ (Γᵛ ▷Rᵛ where-known P) (type-of (known-there P))) where
  opaque
    unfolding Unknownᵛ

    unknown-values : Values (Unknownᵛ P) ⌊ u ⌋ᵗ
    unknown-values Ψ σ = unknown-value (P [ σ ]ᴾᵛ) (u [ _↑Rᵛ {K = where-known P} σ ]ᵛ refl) (known? (P [ σ ]ᴾᵛ))

    unknown-values-shift : Values-shift (Unknownᵛ P) ⌊ u ⌋ᵗ unknown-values
    unknown-values-shift Ψ σ Φ δ = unknown-shift (P [ σ ]ᴾᵛ) (u [ _↑Rᵛ {K = where-known P} σ ]ᵛ refl) δ (known? (P [ σ ]ᴾᵛ)) (known? (P [ σ ∘ᵛ onᵛ δ ]ᴾᵛ))

  opaque
    -- The term of the unknown type that is the given one in the region
    unknown-term : Tmᵛ Γᵛ (Unknownᵛ P)
    unknown-term = valued (Unknownᵛ P) ⌊ u ⌋ᵗ unknown-values unknown-values-shift

    syn-unknown-term : ⌊ unknown-term ⌋ᵗ ≡ ⌊ u ⌋ᵗ
    syn-unknown-term = refl
{-# REWRITE syn-unknown-term #-}

opaque
  unfolding unknown-term unknown-values

  unknown-term-moved : (P : Partlyᵛ Γᵛ i) (u : Tmᵛ (Γᵛ ▷Rᵛ where-known P) (type-of (known-there P))) (σ : Subᵛ Δᵛ Γᵛ) →
    unknown-term P u [ σ ]ᵛ refl ≡ω unknown-term (P [ σ ]ᴾᵛ) (u [ _↑Rᵛ {K = where-known P} σ ]ᵛ refl)
  unknown-term-moved P u σ = valued-moved (Unknownᵛ P) ⌊ u ⌋ᵗ (unknown-values P u) (unknown-values-shift P u) σ
    (unknown-values (P [ σ ]ᴾᵛ) (u [ _↑Rᵛ {K = where-known P} σ ]ᵛ refl)) (unknown-values-shift (P [ σ ]ᴾᵛ) (u [ _↑Rᵛ {K = where-known P} σ ]ᵛ refl)) (λ Ψ δ → refl)

opaque
  unfolding Unknownᵛ

  element : (P : Partlyᵛ (yoᵛ Ψ) i) (t : Tm (cube Ψ) (whole P)) → Value-of P (known? P) t → Tmᵛ (yoᵛ Ψ) (Unknownᵛ P)
  element P t v = tmᵛ (Unknownᵛ P) t v

  value-of : (P : Partlyᵛ (yoᵛ Ψ) i) (x : Tmᵛ (yoᵛ Ψ) (Unknownᵛ P)) → Value-of P (known? P) ⌊ x ⌋ᵗ
  value-of P x = atᵛ (Unknownᵛ P) x

  element-value : (P : Partlyᵛ (yoᵛ Ψ) i) (x : Tmᵛ (yoᵛ Ψ) (Unknownᵛ P)) → element P ⌊ x ⌋ᵗ (value-of P x) ≡ω x
  element-value P x = tm-at (Unknownᵛ P) x

  value-moved : (P : Partlyᵛ (yoᵛ Ψ) i) (x : Tmᵛ (yoᵛ Ψ) (Unknownᵛ P)) (δ : Φ ⇒ Ψ) → shift-of P (known? P) ⌊ x ⌋ᵗ (value-of P x) δ (known? (P [ onᵛ δ ]ᴾᵛ)) ≡ value-of (P [ onᵛ δ ]ᴾᵛ) (x [ onᵛ δ ]ᵛ refl)
  value-moved P x δ = at-shift x δ

  element-there : (P : Partlyᵛ (yoᵛ Ψ) i) (t : Tm (cube Ψ) (whole P)) (v : Value-of P (known? P) t) (f : Known-at P) →
    element P t v [ idᵛ ]ᵛ symω (Unknown-reachedᵛ P (everywhere {K = where-known P} f)) ≡ω tmᵛ (type-of (known-here P f)) t (carry₀ (λ X _ → X) v (reached-value P f (known? P) t))
  element-there P t v f = seen-in (Unknown-reachedᵛ P (everywhere {K = where-known P} f)) v (reached-value P f (known? P) t)

opaque
  unfolding unknown-term unknown-values value-of

  value-of-unknown : (P : Partlyᵛ (yoᵛ Ψ) i) (u : Tmᵛ (yoᵛ Ψ ▷Rᵛ where-known P) (type-of (known-there P))) → value-of P (unknown-term P u) ≡ unknown-value P u (known? P)
  value-of-unknown P u = at-valued (Unknownᵛ P) ⌊ u ⌋ᵗ (unknown-values P u) (unknown-values-shift P u) idᵛ

-- Where the type is known, the term is the given one.
unknown-term-over : (P : Partlyᵛ (yoᵛ Ψ) i) (u : Tmᵛ (yoᵛ Ψ ▷Rᵛ where-known P) (type-of (known-there P))) (f : Known-at P) →
  unknown-term P u [ idᵛ ]ᵛ symω (Unknown-reachedᵛ P (everywhere {K = where-known P} f)) ≡ω placed P u id f
unknown-term-over P u f = transω (congω (λ x → x [ idᵛ ]ᵛ symω (Unknown-reachedᵛ P (everywhere {K = where-known P} f))) (symω (element-value P (unknown-term P u)))) (transω (element-there P ⌊ u ⌋ᵗ _ f)
  (transω (same-tm (trans (cong (λ v → carry₀ (λ X _ → X) v (reached-value P f (known? P) ⌊ u ⌋ᵗ)) (value-of-unknown P u)) (unknown-there P u f (known? P)))) (tm-at (type-of (known-here P f)) (placed P u id f))))
  where
  same-tm : ∀ {A : Tyᵛ (yoᵛ _) _} {t v w} → v ≡ w → tmᵛ A t v ≡ω tmᵛ A t w
  same-tm refl = refl

unknown-term-reached : (P : Partlyᵛ Γᵛ i) (u : Tmᵛ (Γᵛ ▷Rᵛ where-known P) (type-of (known-there P))) (f : Everywhere (where-known P)) →
  unknown-term P u [ idᵛ ]ᵛ symω (Unknown-reachedᵛ P f) ≡ω u [ _,Rᵛ_ {K = where-known P} idᵛ f ]ᵛ refl
unknown-term-reached P u f = equal-over-cubes _ _ refl λ Ψ σ →
  transω (congω (λ x → x [ idᵛ ]ᵛ symω (Unknown-reachedᵛ (P [ σ ]ᴾᵛ) (everywhere-at {K = where-known P} f σ))) (unknown-term-moved P u σ))
    (unknown-term-over (P [ σ ]ᴾᵛ) (u [ _↑Rᵛ {K = where-known P} σ ]ᵛ refl) (at-cube P f σ))

-- What is known of a term
known-part : (P : Partlyᵛ Γᵛ i) → Tmᵛ Γᵛ (Unknownᵛ P) → Tmᵛ (Γᵛ ▷Rᵛ where-known P) (type-of (known-there P))
known-part P x = x [ pRᵛ {K = where-known P} ]ᵛ symω (Unknown-reachedᵛ (P [ pRᵛ {K = where-known P} ]ᴾᵛ) (in-region {K = where-known P}))

known-part-unknown : (P : Partlyᵛ Γᵛ i) (u : Tmᵛ (Γᵛ ▷Rᵛ where-known P) (type-of (known-there P))) → known-part P (unknown-term P u) ≡ω u
known-part-unknown P u = transω (congω (λ x → x [ idᵛ ]ᵛ symω (Unknown-reachedᵛ (P [ pRᵛ {K = where-known P} ]ᴾᵛ) (in-region {K = where-known P}))) (unknown-term-moved P u (pRᵛ {K = where-known P})))
  (unknown-term-reached (P [ pRᵛ {K = where-known P} ]ᴾᵛ) (u [ _↑Rᵛ {K = where-known P} (pRᵛ {K = where-known P}) ]ᵛ refl) (in-region {K = where-known P}))

-- A term of an unknown type is given by what is known of it.
known-there-at : (P : Partlyᵛ (yoᵛ Ψ) i) (x : Tmᵛ (yoᵛ Ψ) (Unknownᵛ P)) (ρ : Φ ⇒ Ψ) (f : Known-at (P [ onᵛ ρ ]ᴾᵛ)) →
  placed P (known-part P x) ρ f ≡ω tmᵛ (type-of (known-at P ρ f)) (⌊ x ⌋ᵗ [ ρ ] refl) (carry₀ (λ X _ → X) (shift-of P (known? P) ⌊ x ⌋ᵗ (value-of P x) ρ (known? (P [ onᵛ ρ ]ᴾᵛ))) (reached-value (P [ onᵛ ρ ]ᴾᵛ) f (known? (P [ onᵛ ρ ]ᴾᵛ)) (⌊ x ⌋ᵗ [ ρ ] refl)))
known-there-at P x ρ f = transω (congω (λ y → y [ idᵛ ]ᵛ symω (Unknown-reachedᵛ (P [ onᵛ ρ ]ᴾᵛ) (everywhere {K = where-known P [ onᵛ ρ ]ᴿ} f))) (symω (element-value (P [ onᵛ ρ ]ᴾᵛ) (x [ onᵛ ρ ]ᵛ refl))))
  (transω (element-there (P [ onᵛ ρ ]ᴾᵛ) (⌊ x ⌋ᵗ [ ρ ] refl) (value-of (P [ onᵛ ρ ]ᴾᵛ) (x [ onᵛ ρ ]ᵛ refl)) f)
    (same-tm (cong (λ v → carry₀ (λ X _ → X) v (reached-value (P [ onᵛ ρ ]ᴾᵛ) f (known? (P [ onᵛ ρ ]ᴾᵛ)) (⌊ x ⌋ᵗ [ ρ ] refl))) (sym (value-moved P x ρ)))))
  where
  same-tm : ∀ {A : Tyᵛ (yoᵛ _) _} {t v w} → v ≡ w → tmᵛ A t v ≡ω tmᵛ A t w
  same-tm refl = refl

unknown-known-over : (P : Partlyᵛ (yoᵛ Ψ) i) (x : Tmᵛ (yoᵛ Ψ) (Unknownᵛ P)) (d : Known? P) (v : Value-of P d ⌊ x ⌋ᵗ) →
  (∀ {Φ} (ρ : Φ ⇒ Ψ) f → placed-value P (known-part P x) ρ f ≡ carry₀ (λ X _ → X) (shift-of P d ⌊ x ⌋ᵗ v ρ (known? (P [ onᵛ ρ ]ᴾᵛ))) (reached-value (P [ onᵛ ρ ]ᴾᵛ) f (known? (P [ onᵛ ρ ]ᴾᵛ)) (⌊ x ⌋ᵗ [ ρ ] refl))) →
  unknown-value P (known-part P x) d ≡ v
unknown-known-over P x (it-is f) v h = trans (h id f) (back-there (known? P))
  where
  back-there : (d : Known? P) → carry₀ (λ X _ → X) (shift-of P (it-is f) ⌊ x ⌋ᵗ v id d) (reached-value P f d ⌊ x ⌋ᵗ) ≡ v
  back-there (it-is f') = shift-of-id P (it-is f) ⌊ x ⌋ᵗ v
  back-there (it-is-not n) = nothing-equal (n f)
unknown-known-over {Ψ = Ψ} P x (it-is-not n) v h = values-equal P _ v λ Φ ρ f → trans (h ρ f) (back-there ρ f (known? (P [ onᵛ ρ ]ᴾᵛ)))
  where
  back-there : ∀ {Φ} (ρ : Φ ⇒ Ψ) f (d : Known? (P [ onᵛ ρ ]ᴾᵛ)) → carry₀ (λ X _ → X) (shift-of P (it-is-not n) ⌊ x ⌋ᵗ v ρ d) (reached-value (P [ onᵛ ρ ]ᴾᵛ) f d (⌊ x ⌋ᵗ [ ρ ] refl)) ≡ value-there v Φ ρ f
  back-there ρ f (it-is f') = refl
  back-there ρ f (it-is-not n') = nothing-equal (n' f)

unknown-known : (P : Partlyᵛ Γᵛ i) (x : Tmᵛ Γᵛ (Unknownᵛ P)) → unknown-term P (known-part P x) ≡ω x
unknown-known P x = equal-over-cubes _ _ refl λ Ψ σ → transω (unknown-term-moved P (known-part P x) σ) (over-cube (P [ σ ]ᴾᵛ) (x [ σ ]ᵛ refl))
  where
  same-element : ∀ {Ψ} {P : Partlyᵛ (yoᵛ Ψ) _} {t v w} → v ≡ w → element P t v ≡ω element P t w
  same-element refl = refl
  values-there-at : ∀ {Ψ} (A : Tyᵛ (yoᵛ Ψ) _) (y : Tmᵛ (yoᵛ Ψ) A) {t v} → (e : y ≡ω tmᵛ A t v) → (s : ⌊ y ⌋ᵗ ≡ t) → carry₀ (λ t _ → Holdsᵛ A t) (atᵛ A y) s ≡ v
  values-there-at A y refl s = refl
  over-cube : ∀ {Ψ} (P : Partlyᵛ (yoᵛ Ψ) _) (x : Tmᵛ (yoᵛ Ψ) (Unknownᵛ P)) → unknown-term P (known-part P x) ≡ω x
  over-cube P x = transω (symω (element-value P (unknown-term P (known-part P x)))) (transω (same-element {P = P} (trans (value-of-unknown P (known-part P x))
    (unknown-known-over P x (known? P) (value-of P x) λ ρ f → values-there-at (type-of (known-at P ρ f)) (placed P (known-part P x) ρ f) (known-there-at P x ρ f) refl))) (element-value P x))

-- Terms of an unknown type are equal if what is known of them is.
known-same : (P : Partlyᵛ Γᵛ i) (x y : Tmᵛ Γᵛ (Unknownᵛ P)) → known-part P x ≡ω known-part P y → x ≡ω y
known-same P x y k = transω (symω (unknown-known P x)) (transω (congω (unknown-term P) k) (unknown-known P y))
