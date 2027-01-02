import Cubes.Decisions

module Terms.EndsCovered (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Universes
open import Syntax.Kan
open import Terms.CarriedPaths
open Decisions decisions using (same-on-face)
open import Cubes.Cube Variables

module _ (Ψ : Cube) (r : Int (cube Ψ)) where
  -- A place can be added before or after going to a face.
  swap : Sub (cube Ψ ▷F r ▷I) (cube Ψ ▷I ▷F r [ pI ]I)
  swap = (pF ↑I) ,F cong (_[ pI ]I) on-face

  back : Sub (cube Ψ ▷I ▷F r [ pI ]I) (cube Ψ ▷F r ▷I)
  back = _,F_ {r = r} (pI ∘ pF) on-face ,I (qI [ pF ]I)

  same-over : (A B : Ty (cube Ψ ▷F r ▷I) i) → (∀ Φ (γ : Φ ⇒ Ψ) (f : r [ γ ]I ≡ finish) → A [ (γ ,F f) ↑I ]T ≡ B [ (γ ,F f) ↑I ]T) → A ≡ B
  same-over A B h = cong (λ X → X [ swap ]T) {A [ back ]T} {B [ back ]T}
    (cong El (same-on-face (Ψ +) (r [ pI ]I) (code (A [ back ]T) refl) (code (B [ back ]T) refl) λ Φ γ f → cong (λ X → code (X [ ⟨ qI [ γ ]I ⟩I ]T) refl) (h Φ (pI ∘ γ) f)))

  -- Ends on a face of a cube are equal if they are equal over every cube that reaches the face.
  same-ends-on : (P Q : Ends (cube Ψ ▷F r) i) → (∀ Φ (γ : Φ ⇒ Ψ) (f : r [ γ ]I ≡ finish) → P [ γ ,F f ]ₑ ≡ Q [ γ ,F f ]ₑ) → P ≡ Q
  same-ends-on (ends-of A x y) (ends-of B x' y') h = then-points (same-over A B λ Φ γ f → cong over (h Φ γ f)) x' y' h
    where
    first-end : ∀ {Γ i} {A : Ty (Γ ▷I) i} {x x' y y'} → ends-of A x y ≡ ends-of A x' y' → x ≡ x'
    first-end refl = refl
    last-end : ∀ {Γ i} {A : Ty (Γ ▷I) i} {x x' y y'} → ends-of A x y ≡ ends-of A x' y' → y ≡ y'
    last-end refl = refl
    both-ends : ∀ {x' y'} → x ≡ x' → y ≡ y' → ends-of A x y ≡ ends-of A x' y'
    both-ends refl refl = refl
    then-points : ∀ {B} → A ≡ B → ∀ x' y' → (∀ Φ (γ : Φ ⇒ Ψ) (f : r [ γ ]I ≡ finish) → ends-of A x y [ γ ,F f ]ₑ ≡ ends-of B x' y' [ γ ,F f ]ₑ) → ends-of A x y ≡ ends-of B x' y'
    then-points refl x' y' h = both-ends (same-on-face Ψ r x x' λ Φ γ f → first-end (h Φ γ f)) (same-on-face Ψ r y y' λ Φ γ f → last-end (h Φ γ f))

unchanging-ends : ∀ Ψ (r : Int (cube Ψ)) (P : Ends (cube Ψ ▷I) i) → (∀ Φ (δ : Φ ⇒ Ψ) → r [ δ ]I ≡ finish → P [ δ ↑I ]ₑ ≡ P [ (δ ∘ pI) ,I start ]ₑ) → Unchangingₑ P r
unchanging-ends Ψ r P h = cong (_[ swap Ψ r ]ₑ) (same-ends-on (Ψ +) (r [ pI ]I) (P [ pF ]ₑ) (P [ (pI ∘ pF) ,I start ]ₑ) λ Φ γ f → cong (_[ ⟨ qI [ γ ]I ⟩I ]ₑ) (h Φ (pI ∘ γ) f))

unchanging-type : ∀ Ψ (r : Int (cube Ψ)) (A : Ty (cube Ψ ▷I) i) → (∀ Φ (δ : Φ ⇒ Ψ) → r [ δ ]I ≡ finish → A [ δ ↑I ]T ≡ A [ (δ ∘ pI) ,I start ]T) → Unchanging A r
unchanging-type Ψ r A h = same-over Ψ r (A [ pF ↑I ]T) (A [ (pF ∘ pI) ,I start ]T) h
