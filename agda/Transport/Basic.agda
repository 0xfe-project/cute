module Transport.Basic where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Numbers
open import Syntax.Small
open import Syntax.Universes
open import Transport

-- The types of numbers, the unit type, the empty type and the universes do not depend on variables, so every line of them is constant and nothing happens.
numbers : Transport (ℕ {Γ})
numbers = record { transport = λ σ r h t → t ; transport[] = λ σ r h t δ → refl ; transport-reached = λ σ r h t f c e → refl }

units : Transport (Unit {Γ})
units = record { transport = λ σ r h t → t ; transport[] = λ σ r h t δ → refl ; transport-reached = λ σ r h t f c e → refl }

empties : Transport (Empty {Γ})
empties = record { transport = λ σ r h t → t ; transport[] = λ σ r h t δ → refl ; transport-reached = λ σ r h t f c e → refl }

universes : Transport (U {Γ} i)
universes = record { transport = λ σ r h t → t ; transport[] = λ σ r h t δ → refl ; transport-reached = λ σ r h t f c e → refl }

raised : {A : Ty Γ i} → Transport A → Transport (Up A)
raised {A = A} T = record
  { transport = λ σ r h t → raise {A = A [ σ ∘ ⟨ finish ⟩I ]T} (transport T σ r h (lower {A = A [ σ ∘ ⟨ start ⟩I ]T} t refl refl)) refl
  ; transport[] = λ σ r h t δ → cong (λ v → raise {A = A [ σ ∘ (δ ,I finish) ]T} v refl) (transport[] T σ r h (lower {A = A [ σ ∘ ⟨ start ⟩I ]T} t refl refl) δ)
  ; transport-reached = λ σ r h t f c e → trans
      (cong (λ v → raise {A = A [ σ ∘ ⟨ finish ⟩I ]T} v refl)
        (transport-reached T σ r h (lower {A = A [ σ ∘ ⟨ start ⟩I ]T} t refl refl) f c (cong (A [_]T) (constant-places c id finish start))))
      refl }
