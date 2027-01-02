module Cubes.KanReached (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Model.Sorts using (Σω; fst; snd; _,_; fstω)
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Cubes.Kan Variables
open import Cubes.KanTypes Variables

-- An element over a cube together with its type and its value
record Valued (Ψ : Cube) (i : Nat) : Set (lsuc (lev i)) where
  constructor valued
  field
    kind : About Ψ i
    element : Tm (cube Ψ) (type kind)
    worth : holds (said kind) Ψ id element
open Valued public

_∣ᵛ_ : {Ψ Φ : Cube} → Valued Ψ i → (ρ : Φ ⇒ Ψ) → Valued Φ i
valued (about A L) t v ∣ᵛ ρ = valued (about (A [ ρ ]T) (L ∥ ρ)) (t [ ρ ] refl) (shift L _ id t v _ ρ)

valued-moved : {Ψ : Cube} {X Y : About Ψ i} (e : X ≡ Y) (t : Tm (cube Ψ) (type X)) (v : holds (said X) Ψ id t) →
  valued X t v ≡ valued Y (t [ id ] sym (cong type e)) (moved-to e t v)
valued-moved refl t v = refl

valued-same : {Ψ : Cube} {X : About Ψ i} {t u : Tm (cube Ψ) (type X)} (e : t ≡ u) {v : holds (said X) Ψ id t} {w : holds (said X) Ψ id u} →
  carry₀ (λ t _ → holds (said X) Ψ id t) v e ≡ w → valued X t v ≡ valued X u w
valued-same refl refl = refl

-- Carrying on a reached face does not change the element.
move-valued : {Ψ : Cube} {A : Ty (cube Ψ) i} {L : Local Ψ i A} (M : Moves L) → ∀ Φ (ρ : (Φ +) ⇒ Ψ) r c h t tᴹ (f : r ≡ finish) →
  about (A [ ρ ∘ ⟨ start ⟩I ]T) (L ∥ (ρ ∘ ⟨ start ⟩I)) ≡ about (A [ ρ ∘ ⟨ finish ⟩I ]T) (L ∥ (ρ ∘ ⟨ finish ⟩I)) →
  valued (about (A [ ρ ∘ ⟨ finish ⟩I ]T) (L ∥ (ρ ∘ ⟨ finish ⟩I))) (transp (A [ ρ ]T) r c t refl) (move M Φ ρ r c h t tᴹ) ≡
    valued (about (A [ ρ ∘ ⟨ start ⟩I ]T) (L ∥ (ρ ∘ ⟨ start ⟩I))) t tᴹ
move-valued {A = A} {L} M Φ ρ r c h t tᴹ f E = trans
  (valued-same {X = about (A [ ρ ∘ ⟨ finish ⟩I ]T) (L ∥ (ρ ∘ ⟨ finish ⟩I))} (transp-reached {A = A [ ρ ]T} {r} {c} {t} {d = refl} f) (move-reached M Φ ρ r c h t tᴹ f (sym (cong type E)) E))
  (sym (valued-moved E t tᴹ))

-- The type of the elements of Aᴹ at an element of the context
kind-at : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} → Tyᴹ Γᴹ i A → ∀ {Ψ} {γ : Sub (cube Ψ) Γ} → Elem Γᴹ Ψ γ → About Ψ i
kind-at {A = A} Aᴹ {γ = γ} x = about (A [ γ ]T) (here Aᴹ x)

transpᶜ-reached : {Γᴹ : Conᴹ Γ} {A : Ty (Γ ▷I) i} (Aᴷ : Tyᴷ (Γᴹ ▷Iᴹ) i A) (r : Int Γ) (c : Unchanging A r) (h : Stays Aᴷ r) {t : Tm Γ (A [ ⟨ start ⟩I ]T)} (tᴹ : Tmᴹ Γᴹ (raw Aᴷ [ oneI startᴹ ]ᶜ) t) →
  ∀ Ψ γ (x : Elem Γᴹ Ψ γ) → r [ γ ]I ≡ finish → kind-at (raw Aᴷ [ oneI startᴹ ]ᶜ) x ≡ kind-at (raw Aᴷ [ oneI finishᴹ ]ᶜ) x →
  valued (kind-at (raw Aᴷ [ oneI finishᴹ ]ᶜ) x) (transp A r c t refl [ γ ] refl) (value (transpᶜ Aᴷ r c h tᴹ) Ψ γ x) ≡ valued (kind-at (raw Aᴷ [ oneI startᴹ ]ᶜ) x) (t [ γ ] refl) (value tᴹ Ψ γ x)
transpᶜ-reached {A = A} Aᴷ r c h {t} tᴹ Ψ γ x f E = move-valued (moves Aᴷ (Ψ +) (γ ↑I) (onward x)) Ψ id (r [ γ ]I) _ _ (t [ γ ] refl) (value tᴹ Ψ γ x) f E

-- Equal elements with the same type and term have equal values.
from-valued : ∀ {Ψ i} {X : About Ψ i} {t : Tm (cube Ψ) (type X)} {v w : holds (said X) Ψ id t} → valued X t v ≡ valued X t w → v ≡ w
from-valued {X = X} {t} {v} s = found s refl refl
  where
  found : ∀ {z} → valued X t v ≡ z → (k : kind z ≡ X) (e : element z [ id ] sym (cong type k) ≡ t) → v ≡ carry₀ (λ t _ → holds (said X) _ id t) (moved-to k (element z) (worth z)) e
  found refl k e = refl

-- Equal terms have the same values if each of them says the same over every cube.
tm-same : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {Aᴹ : Tyᴹ Γᴹ i A} {t u : Tm Γ A} (tᴹ : Tmᴹ Γᴹ Aᴹ t) (uᴹ : Tmᴹ Γᴹ Aᴹ u) (e : t ≡ u) →
  (∀ Ψ γ (x : Elem Γᴹ Ψ γ) → valued (about (A [ γ ]T) (here Aᴹ x)) (t [ γ ] refl) (value tᴹ Ψ γ x) ≡ valued (about (A [ γ ]T) (here Aᴹ x)) (u [ γ ] refl) (value uᴹ Ψ γ x)) →
  _≡ω_ {A = Σω (Tm Γ A) (Tmᴹ Γᴹ Aᴹ)} (t , tᴹ) (u , uᴹ)
tm-same {A = A} {Aᴹ} {t} tᴹ uᴹ refl h = on-second (tm-equal tᴹ uᴹ λ Ψ γ x → from-valued (h Ψ γ x))
  where
  on-second : {v w : Tmᴹ _ Aᴹ t} → v ≡ω w → _≡ω_ {A = Σω (Tm _ A) (Tmᴹ _ Aᴹ)} (t , v) (t , w)
  on-second refl = refl

valued-cast : {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ Γᴹ i B} (e : Bᴹ is Aᴹ) → ∀ Ψ γ (x : Elem Γᴹ Ψ γ) u v →
  valued (kind-at Bᴹ x) (u [ id ] cong (_[ γ ]T) (fstω e)) (cast {Aᴹ = Aᴹ} {Bᴹ} e Ψ γ x u v) ≡ valued (kind-at Aᴹ x) u v
valued-cast refl Ψ γ x u v = refl

kinds-same : {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ Γᴹ i B} → Bᴹ is Aᴹ → ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) → kind-at Aᴹ x ≡ kind-at Bᴹ x
kinds-same refl x = refl
