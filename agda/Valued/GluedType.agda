import Cubes.Decisions

module Valued.GluedType (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Terms.Gluing using (Gluing; face; _[_]ᴳ)
open import Syntax.Glued
open import Cubes.Base Variables hiding (says)
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Cubes Variables
open import Valued.Equivalences Variables decisions
open import Valued.Gluings Variables decisions
open import Valued.GluedValues Variables decisions
open import Valued.Described Variables
open Decisions decisions

-- What a value of a glued type is, once it is known whether the face is reached
ValueAt : (g : Gluingᵛ (yoᵛ Ψ) i) → Reached? (faceᵛ g) → Tm (cube Ψ) (Glued ⌊ g ⌋ᴳ) → Set (lev i)
ValueAt g (is-reached f) t = Holdsᵛ (type-of (top-at g id f)) (on-top g t id f)
ValueAt g (not-reached n) t = Parts g t

same-value-terms : (A : Tyᵛ (yoᵛ Ψ) i) (t : Tm (cube Ψ) ⌊ A ⌋ᵀ) {v w : Holdsᵛ A t} → v ≡ w → tmᵛ A t v ≡ω tmᵛ A t w
same-value-terms A t refl = refl

-- The parts over a cube that replaces the places
moved-parts : (g : Gluingᵛ (yoᵛ Ψ) i) (t : Tm (cube Ψ) (Glued ⌊ g ⌋ᴳ)) → Parts g t → (δ : Φ ⇒ Ψ) → Parts (g [ onᵛ δ ]ᴳᵛ) (t [ δ ] refl)
moved-parts g t (parts b a m h) δ = parts
  (shiftᵛ (type-of (belowᵛ g)) (unglue {g = ⌊ g ⌋ᴳ} t refl refl) b δ)
  (λ Φ' ρ f → a Φ' (δ ∘ ρ) f)
  (λ Φ' ρ f Φ'' ρ' → m Φ' (δ ∘ ρ) f Φ'' ρ')
  (λ Φ' ρ f → transω (h Φ' (δ ∘ ρ) f) (moved-value ρ))
  where
  moved-value : ∀ {Φ'} (ρ : Φ' ⇒ _) → tmᵛ (type-of (belowᵛ g)) (unglue {g = ⌊ g ⌋ᴳ} t refl refl) b [ onᵛ (δ ∘ ρ) ]ᵛ refl ≡ω
    tmᵛ (type-of (belowᵛ g) [ onᵛ δ ]ᵛᵀ) (unglue {g = ⌊ g ⌋ᴳ} t refl refl [ δ ] refl) (shiftᵛ (type-of (belowᵛ g)) (unglue {g = ⌊ g ⌋ᴳ} t refl refl) b δ) [ onᵛ ρ ]ᵛ refl
  moved-value ρ = same-value-terms (type-of (belowᵛ g) [ onᵛ (δ ∘ ρ) ]ᵛᵀ) (unglue {g = ⌊ g ⌋ᴳ} t refl refl [ δ ∘ ρ ] refl) (sym (shift-∘ᵛ (type-of (belowᵛ g)) (unglue {g = ⌊ g ⌋ᴳ} t refl refl) b δ ρ))

shift-value : (g : Gluingᵛ (yoᵛ Ψ) i) (d : Reached? (faceᵛ g)) (t : Tm (cube Ψ) (Glued ⌊ g ⌋ᴳ)) → ValueAt g d t → (δ : Φ ⇒ Ψ) (d' : Reached? (faceᵛ g [ δ ]I)) → ValueAt (g [ onᵛ δ ]ᴳᵛ) d' (t [ δ ] refl)
shift-value g (is-reached f) t v δ (is-reached f') = shiftᵛ (type-of (top-at g id f)) (on-top g t id f) v δ
shift-value g (is-reached f) t v δ (not-reached n) = nothing-from (n (cong (_[ δ ]I) f))
shift-value g (not-reached n) t v δ (is-reached f') = Parts.top-value v _ δ f'
shift-value g (not-reached n) t v δ (not-reached n') = moved-parts g t v δ

shift-value-id : (g : Gluingᵛ (yoᵛ Ψ) i) (d : Reached? (faceᵛ g)) (t : Tm (cube Ψ) (Glued ⌊ g ⌋ᴳ)) (v : ValueAt g d t) → shift-value g d t v id d ≡ v
shift-value-id g (is-reached f) t v = shift-idᵛ (type-of (top-at g id f)) (on-top g t id f) v
shift-value-id g (not-reached n) t v = parts-equal g _ v (shift-idᵛ (type-of (belowᵛ g)) (unglue {g = ⌊ g ⌋ᴳ} t refl refl) (Parts.below-value v)) λ _ _ _ → refl

shift-value-∘ : (g : Gluingᵛ (yoᵛ Ψ) i) (d : Reached? (faceᵛ g)) (t : Tm (cube Ψ) (Glued ⌊ g ⌋ᴳ)) (v : ValueAt g d t) (δ : Φ ⇒ Ψ) (d' : Reached? (faceᵛ g [ δ ]I)) (δ' : Φ' ⇒ Φ) (d'' : Reached? (faceᵛ g [ δ ∘ δ' ]I)) →
  shift-value (g [ onᵛ δ ]ᴳᵛ) d' (t [ δ ] refl) (shift-value g d t v δ d') δ' d'' ≡ shift-value g d t v (δ ∘ δ') d''
shift-value-∘ g (is-reached f) t v δ (is-reached f') δ' (is-reached f'') = shift-∘ᵛ (type-of (top-at g id f)) (on-top g t id f) v δ δ'
shift-value-∘ g (is-reached f) t v δ (is-reached f') δ' (not-reached n'') = nothing-equal (n'' (cong (_[ δ' ]I) f'))
shift-value-∘ g (is-reached f) t v δ (not-reached n') δ' d'' = nothing-equal (n' (cong (_[ δ ]I) f))
shift-value-∘ g (not-reached n) t v δ (is-reached f') δ' (is-reached f'') = Parts.top-shift v _ δ f' _ δ'
shift-value-∘ g (not-reached n) t v δ (is-reached f') δ' (not-reached n'') = nothing-equal (n'' (cong (_[ δ' ]I) f'))
shift-value-∘ g (not-reached n) t v δ (not-reached n') δ' (is-reached f'') = refl
shift-value-∘ g (not-reached n) t v δ (not-reached n') δ' (not-reached n'') =
  parts-equal (g [ onᵛ (δ ∘ δ') ]ᴳᵛ) _ _ (shift-∘ᵛ (type-of (belowᵛ g)) (unglue {g = ⌊ g ⌋ᴳ} t refl refl) (Parts.below-value v) δ δ') λ _ _ _ → refl

opaque
  Gluedᵛ : Gluingᵛ Γᵛ i → Tyᵛ Γᵛ i
  Gluedᵛ g = describe (described (Glued ⌊ g ⌋ᴳ)
    (λ Ψ σ → ValueAt (g [ σ ]ᴳᵛ) (decide Ψ (faceᵛ g [ ⌊ σ ⌋ˢ ]I)))
    (λ Ψ σ t v Φ δ → shift-value (g [ σ ]ᴳᵛ) (decide Ψ (faceᵛ g [ ⌊ σ ⌋ˢ ]I)) t v δ (decide Φ (faceᵛ g [ ⌊ σ ⌋ˢ ∘ δ ]I)))
    (λ Ψ σ → shift-value-id (g [ σ ]ᴳᵛ) (decide Ψ (faceᵛ g [ ⌊ σ ⌋ˢ ]I)))
    (λ Ψ σ t v Φ δ Φ' δ' → shift-value-∘ (g [ σ ]ᴳᵛ) (decide Ψ (faceᵛ g [ ⌊ σ ⌋ˢ ]I)) t v δ (decide Φ (faceᵛ g [ ⌊ σ ⌋ˢ ∘ δ ]I)) δ' (decide Φ' (faceᵛ g [ ⌊ σ ⌋ˢ ∘ δ ∘ δ' ]I))))

  syn-Glued : {g : Gluingᵛ Γᵛ i} → ⌊ Gluedᵛ g ⌋ᵀ ≡ Glued ⌊ g ⌋ᴳ
  syn-Glued = refl
  Glued[]ᵛ : {g : Gluingᵛ Γᵛ i} {σ : Subᵛ Δᵛ Γᵛ} → Gluedᵛ g [ σ ]ᵛᵀ ≡ω Gluedᵛ (g [ σ ]ᴳᵛ)
  Glued[]ᵛ = refl
{-# REWRITE syn-Glued Glued[]ᵛ #-}

-- Where the face is reached, the values are those of the type that is given there.
reached-value : (g : Gluingᵛ (yoᵛ Ψ) i) (f : faceᵛ g ≡ finish) (d : Reached? (faceᵛ g)) (t : Tm (cube Ψ) (Glued ⌊ g ⌋ᴳ)) → ValueAt g d t ≡ Holdsᵛ (type-of (top-at g id f)) (on-top g t id f)
reached-value g f (is-reached f') t = refl
reached-value g f (not-reached n) t = nothing-equal (n f)

reached-shift : (g : Gluingᵛ (yoᵛ Ψ) i) (f : faceᵛ g ≡ finish) (d : Reached? (faceᵛ g)) (t : Tm (cube Ψ) (Glued ⌊ g ⌋ᴳ)) (v : ValueAt g d t) (δ : Φ ⇒ Ψ) (d' : Reached? (faceᵛ g [ δ ]I)) →
  carry₀ (λ X _ → X) (shift-value g d t v δ d') (reached-value (g [ onᵛ δ ]ᴳᵛ) (cong (_[ δ ]I) f) d' (t [ δ ] refl)) ≡ shiftᵛ (type-of (top-at g id f)) (on-top g t id f) (carry₀ (λ X _ → X) v (reached-value g f d t)) δ
reached-shift g f (is-reached f') t v δ (is-reached f'') = refl
reached-shift g f (is-reached f') t v δ (not-reached n) = nothing-equal (n (cong (_[ δ ]I) f))
reached-shift g f (not-reached n) t v δ d' = nothing-equal (n f)

opaque
  unfolding Gluedᵛ

  Glued-reachedᵛ : (g : Gluingᵛ Γᵛ i) (f : faceᵛ g ≡ finish) → Gluedᵛ g ≡ω type-of (topᵛ g) [ _,Fᵛ_ {r = faceᵛ g} idᵛ f ]ᵛᵀ
  Glued-reachedᵛ g f = transω (describe-same (Glued-reached ⌊ g ⌋ᴳ f)
      (λ Ψ σ → ValueAt (g [ σ ]ᴳᵛ) (decide Ψ (faceᵛ g [ ⌊ σ ⌋ˢ ]I))) (λ Ψ σ → Holdsᵛ (type-of (topᵛ g) [ _,Fᵛ_ {r = faceᵛ g} σ (cong (_[ ⌊ σ ⌋ˢ ]I) f) ]ᵛᵀ))
      (λ Ψ σ t v Φ δ → shift-value (g [ σ ]ᴳᵛ) (decide Ψ (faceᵛ g [ ⌊ σ ⌋ˢ ]I)) t v δ (decide Φ (faceᵛ g [ ⌊ σ ⌋ˢ ∘ δ ]I))) (λ Ψ σ t v Φ δ → shiftᵛ (type-of (topᵛ g) [ _,Fᵛ_ {r = faceᵛ g} σ (cong (_[ ⌊ σ ⌋ˢ ]I) f) ]ᵛᵀ) t v δ)
      (λ Ψ σ t → reached-value (g [ σ ]ᴳᵛ) (cong (_[ ⌊ σ ⌋ˢ ]I) f) (decide Ψ (faceᵛ g [ ⌊ σ ⌋ˢ ]I)) t)
      (λ Ψ σ t v Φ δ → reached-shift (g [ σ ]ᴳᵛ) (cong (_[ ⌊ σ ⌋ˢ ]I) f) (decide Ψ (faceᵛ g [ ⌊ σ ⌋ˢ ]I)) t v δ (decide Φ (faceᵛ g [ ⌊ σ ⌋ˢ ∘ δ ]I))))
    (symω (described-again {A = type-of (topᵛ g) [ _,Fᵛ_ {r = faceᵛ g} idᵛ f ]ᵛᵀ}))
