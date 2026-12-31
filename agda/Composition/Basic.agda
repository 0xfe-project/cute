module Composition.Basic where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Numbers
open import Syntax.Compositions
open import Syntax.Universes
open import Composition

numbers : Composition (ℕ {Γ})
compose numbers σ {r} {s} c u a b = hcomp {r = r} {s} c u a b refl
compose[] numbers δ = refl
compose-reached numbers {r = r} {s} {c} {u} {a} {b} f = hcomp-reached {r = r} {s} {c} {u} {a} {b} f

raised : {A : Ty Γ i} → Composition A → Composition (Up A)
raised {A = A} C = record
  { compose = λ σ {r} {s} c u a b → raise {A = A [ σ ]T} (compose C σ {r} {s} c (down (σ ∘ pI ∘ pF) u) (down σ a) (cong (down (σ ∘ pF)) b)) refl
  ; compose[] = λ {_} {_} {σ} {r} {s} {c} {u} {a} {b} δ → cong (λ v → raise {A = A [ σ ∘ δ ]T} v refl)
      (compose[] C {σ = σ} {r} {s} {c} {down (σ ∘ pI ∘ pF) u} {down σ a} {cong (down (σ ∘ pF)) b} δ)
  ; compose-reached = λ {_} {σ} {r} {s} {c} {u} {a} {b} f → cong (λ v → raise {A = A [ σ ]T} v refl)
      (compose-reached C {σ = σ} {r} {s} {c} {down (σ ∘ pI ∘ pF) u} {down σ a} {cong (down (σ ∘ pF)) b} f) }
  where
  down : ∀ {Δ} (σ : Sub Δ _) → Tm Δ (Up A [ σ ]T) → Tm Δ (A [ σ ]T)
  down σ t = lower {A = A [ σ ]T} t refl refl
