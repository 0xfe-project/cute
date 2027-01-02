import Cubes.Decisions

module Cubes.Unchanged (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Syntax.Universes
open import Cubes.Base Variables
open import Cubes.Decisions Variables
open Decisions decisions

-- A line of types stays the same on a face if it does at everything that reaches the face.
unchanging-on : ∀ {Ψ} (A : Ty (cube Ψ ▷I) i) (r : Int (cube Ψ)) → (∀ Φ (δ : Φ ⇒ Ψ) → r [ δ ]I ≡ finish → A [ δ ↑I ]T ≡ A [ (δ ∘ pI) ,I start ]T) → Unchanging A r
unchanging-on {Ψ = Ψ} A r h = cong (λ c → El c [ _,F_ {r = r [ pI ]I} (pF {r = r} ↑I) (cong (_[ pI ]I) on-face) ]T) same-codes
  where
  same-codes : code (A [ pF {r = r [ pI ]I} ]T) refl ≡ code (A [ ((pI ∘ pF {r = r [ pI ]I}) ,I start) ]T) refl
  same-codes = same-on-face (Ψ +) (r [ pI ]I) _ _ λ Φ γ f → cong (λ X → code (X [ ⟨ qI [ γ ]I ⟩I ]T) refl) (h Φ (pI ∘ γ) f)
