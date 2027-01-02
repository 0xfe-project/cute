import Cubes.Decisions

module Valued.EndPoints (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Terms.CarriedPaths using (Ends; ends-of; _[_]ₑ; Unchangingₑ)
import Terms.CarriedPaths
open import Terms.EndsCovered Variables decisions using (unchanging-ends)
open import Cubes.Base Variables
open import Cubes.Kan Variables
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables using (same-terms)
open import Valued.Cubes Variables
open import Valued.Points Variables decisions
open import Valued.Ends Variables decisions

plain-left : {A : Ty (Γ ▷I) i} {x x' : Tm Γ (A [ ⟨ start ⟩I ]T)} {y y' : Tm Γ (A [ ⟨ finish ⟩I ]T)} → ends-of A x y ≡ ends-of A x' y' → x ≡ x'
plain-left refl = refl

plain-right : {A : Ty (Γ ▷I) i} {x x' : Tm Γ (A [ ⟨ start ⟩I ]T)} {y y' : Tm Γ (A [ ⟨ finish ⟩I ]T)} → ends-of A x y ≡ ends-of A x' y' → y ≡ y'
plain-right refl = refl

left-equal : {A : Kan (Γᵛ ▷Iᵛ) i} {x x' : Tmᵛ Γᵛ (type-of A [ ⟨ start ⟩Iᵛ ]ᵛᵀ)} {y y' : Tmᵛ Γᵛ (type-of A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)} → ends-ofᵛ A x y ≡ω ends-ofᵛ A x' y' → x ≡ω x'
left-equal refl = refl

right-equal : {A : Kan (Γᵛ ▷Iᵛ) i} {x x' : Tmᵛ Γᵛ (type-of A [ ⟨ start ⟩Iᵛ ]ᵛᵀ)} {y y' : Tmᵛ Γᵛ (type-of A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)} → ends-ofᵛ A x y ≡ω ends-ofᵛ A x' y' → y ≡ω y'
right-equal refl = refl

plain-same-ends : {F G : Endsᵛ Γᵛ i} → F ≡ω G → plain-ends F ≡ plain-ends G
plain-same-ends refl = refl

-- Ends are equal if they are equal as ends of the language and over every cube.
ends-equal : {F G : Endsᵛ Γᵛ i} → plain-ends F ≡ plain-ends G → (∀ Ψ (σ : Subᵛ (yoᵛ Ψ) Γᵛ) → F [ σ ]ₑᵛ ≡ω G [ σ ]ₑᵛ) → F ≡ω G
ends-equal {F = ends-ofᵛ A x y} {ends-ofᵛ B x' y'} e h = then-ends (kans-equal (cong Terms.CarriedPaths.over e) λ Ψ γ z →
    transω (symω (at-place A (fromᵛ z))) (transω (congω (λ Q → over Q [ ⟨ qI [ ⌊ fromᵛ z ⌋ˢ ]I ⟩Iᵛ ]ᴷᵛ) (h Ψ (pIᵛ ∘ᵛ fromᵛ z))) (at-place B (fromᵛ z)))) x' y' e h
  where
  at-place : ∀ {Ψ} (C : Kan (_ ▷Iᵛ) _) (σ : Subᵛ (yoᵛ Ψ) (_ ▷Iᵛ)) → C [ (pIᵛ ∘ᵛ σ) ,Iᵛ (qI [ ⌊ σ ⌋ˢ ]I) ]ᴷᵛ ≡ω C [ σ ]ᴷᵛ
  at-place C σ = congω (C [_]ᴷᵛ) (from-partsᵛ σ)
  then-ends : ∀ {B} → A ≡ω B → ∀ x' y' → plain-ends (ends-ofᵛ A x y) ≡ plain-ends (ends-ofᵛ B x' y') → (∀ Ψ (σ : Subᵛ (yoᵛ Ψ) _) → ends-ofᵛ A x y [ σ ]ₑᵛ ≡ω ends-ofᵛ B x' y' [ σ ]ₑᵛ) → ends-ofᵛ A x y ≡ω ends-ofᵛ B x' y'
  then-ends refl x' y' e h = then-points (terms-equal (plain-left e) λ Ψ γ z → left-equal (h Ψ (fromᵛ z))) (terms-equal (plain-right e) λ Ψ γ z → right-equal (h Ψ (fromᵛ z)))
    where
    then-points : ∀ {x' y'} → x ≡ω x' → y ≡ω y' → ends-ofᵛ A x y ≡ω ends-ofᵛ A x' y'
    then-points refl refl = refl

-- A line of ends stays the same where r is reached if it does so over every cube.
Same-endsᵛ : Endsᵛ (yoᵛ Ψ) i → ∀ Φ → (Φ +) ⇒ Ψ → Prop
Same-endsᵛ Q Φ ρ = Q [ onᵛ {yoᵛ (Φ +)} ρ ]ₑᵛ ≡ω Q [ onᵛ {yoᵛ (Φ +)} (ρ ∘ ⟨ start ⟩I ∘ pI) ]ₑᵛ

same-end-lines : (Q : Endsᵛ (yoᵛ Ψ) i) (ρ : (Φ +) ⇒ Ψ) (r : Int (cube Φ)) → (∀ Φ' (δ : Φ' ⇒ Φ) → r [ δ ]I ≡ finish → Same-endsᵛ Q Φ' (ρ ∘ (δ ↑I))) →
  Unchangingₑᵛ (Q [ onᵛ {yoᵛ Φ ▷Iᵛ} ρ ]ₑᵛ) r
same-end-lines {Φ = Φ} Q ρ r h = ends-equal
  (unchanging-ends Φ r (plain-ends Q [ ρ ]ₑ) λ Φ' δ f → plain-same-ends {F = Q [ onᵛ {yoᵛ (Φ' +)} (ρ ∘ (δ ↑I)) ]ₑᵛ} {Q [ onᵛ {yoᵛ (Φ' +)} (ρ ∘ (δ ↑I) ∘ ⟨ start ⟩I ∘ pI) ]ₑᵛ} (h Φ' δ f))
  λ Φ' σ → congω (_[ onᵛ {yoᵛ Φ'} {Φ' +} ⟨ qI [ ⌊ σ ⌋ˢ ]I ⟩I ]ₑᵛ) (h Φ' (pF ∘ pI ∘ ⌊ σ ⌋ˢ) (cong (_[ pI ∘ ⌊ σ ⌋ˢ ]I) on-face))
