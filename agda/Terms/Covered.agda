import Cubes.Decisions

module Terms.Covered (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Functions
open import Syntax.Pairs
open import Syntax.Universes
open import Syntax.Kan
open Decisions decisions using (same-on-face)
open import Cubes.Cube Variables

-- A dependent type can be written as a term of a type that does not depend on anything.
Families : (i : Nat) → Ty Γ (suc i)
Families i = Σ (U i) (Π (Up (El (q refl))) (U i))

written : Family Γ i → Tm Γ (Families i)
written F = pair {A = U _} {Π (Up (El (q refl))) (U _)} (code (dom F) refl)
  (lam {A = Up (dom F)} {U _} (code (cod F [ p , lower {A = dom F [ p ]T} (q refl) refl refl [ refl ] ]T) refl) refl) refl

read-back : Tm Γ (Families i) → Family Γ i
read-back {i = i} t = family (El f) (El (app {A = Up (El f) [ p ]T} {U i} (part₂ {A = U i} {Π (Up (El (q refl))) (U i)} t refl refl [ p ] refl) refl (raise {A = El f [ p ]T} (q refl) refl) refl))
  where
  f = part₁ {A = U i} {Π (Up (El (q refl))) (U i)} t refl refl

read-written : (F : Family Γ i) → read-back (written F) ≡ F
read-written F = refl

written-moved : (F : Family Γ i) (σ : Sub Δ Γ) → written F [ σ ] refl ≡ written (F [ σ ]₂)
written-moved F σ = refl

-- Dependent types on a face of a cube are equal if they are equal over every cube that reaches the face.
same-family : ∀ Ψ (r : Int (cube Ψ)) (F G : Family (cube Ψ ▷F r) i) → (∀ Φ (γ : Φ ⇒ Ψ) (f : r [ γ ]I ≡ finish) → F [ γ ,F f ]₂ ≡ G [ γ ,F f ]₂) → F ≡ G
same-family Ψ r F G h = trans (sym (read-written F)) (trans (cong read-back (same-on-face Ψ r (written F) (written G) λ Φ γ f →
  trans (written-moved F (γ ,F f)) (trans (cong written (h Φ γ f)) (sym (written-moved G (γ ,F f)))))) (read-written G))

unchanging-points : ∀ Ψ (r : Int (cube Ψ)) (F : Family (cube Ψ ▷I) i) → (∀ Φ (δ : Φ ⇒ Ψ) → r [ δ ]I ≡ finish → F [ δ ↑I ]₂ ≡ F [ (δ ∘ pI) ,I start ]₂) → Unchanging₂ F r
unchanging-points Ψ r F h = cong (_[ swap ]₂) (same-family (Ψ +) (r [ pI ]I) (F [ pF ]₂) (F [ (pI ∘ pF) ,I start ]₂) λ Φ γ f → cong (_[ ⟨ qI [ γ ]I ⟩I ]₂) (h Φ (pI ∘ γ) f))
  where
  swap : Sub (cube Ψ ▷F r ▷I) (cube Ψ ▷I ▷F r [ pI ]I)
  swap = (pF ↑I) ,F cong (_[ pI ]I) on-face
