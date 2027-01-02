module Cubes.Faces (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Model.Sorts using (Σω; fst; snd; _,_; fstω)
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts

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
