module Composition where

open import Equality
open import Syntax

-- What it means that sides can be composed in a type, wherever its variables are replaced.
-- The sides are lines that are given on a face r and start at the base. The result is where they finish.
record Composition {Γ : Con} {i : Nat} (A : Ty Γ i) : Set where
  field
    compose : ∀ {Δ} (σ : Sub Δ Γ) {r : Int Δ} {s : Int (Δ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Δ ▷I ▷F s) (A [ σ ∘ pI ∘ pF ]T)) (a : Tm Δ (A [ σ ]T)) →
      a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl → Tm Δ (A [ σ ]T)
    compose[] : ∀ {Δ Θ} {σ : Sub Δ Γ} {r : Int Δ} {s : Int (Δ ▷I)} {c : s ≡ r [ pI ]I} {u : Tm (Δ ▷I ▷F s) (A [ σ ∘ pI ∘ pF ]T)} {a : Tm Δ (A [ σ ]T)}
      {b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl} (δ : Sub Θ Δ) →
      compose σ {r} {s} c u a b [ δ ] refl ≡
        compose (σ ∘ δ) {r [ δ ]I} {s [ δ ↑I ]I} (cong (_[ δ ↑I ]I) c) (u [ δ ↑I ↑F ] refl) (a [ δ ] refl) (cong (λ v → v [ δ ↑F ] refl) b)
    compose-reached : ∀ {Δ} {σ : Sub Δ Γ} {r : Int Δ} {s : Int (Δ ▷I)} {c : s ≡ r [ pI ]I} {u : Tm (Δ ▷I ▷F s) (A [ σ ∘ pI ∘ pF ]T)} {a : Tm Δ (A [ σ ]T)}
      {b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl} (f : r ≡ finish) → compose σ {r} {s} c u a b ≡ u [ sides-finish c f ] refl
open Composition public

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

-- After a replacement that reaches the face, a composition is where the sides finish.
finishes : {A : Ty Γ i} (C : Composition A) (σ : Sub Δ Γ) {r : Int Δ} {s : Int (Δ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Δ ▷I ▷F s) (A [ σ ∘ pI ∘ pF ]T)) (a : Tm Δ (A [ σ ]T))
  (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl) (δ : Sub Θ Δ) → r [ δ ]I ≡ finish → (g : s [ δ ,I finish ]I ≡ finish) →
  compose C σ {r} {s} c u a b [ δ ] refl ≡ u [ (δ ,I finish) ,F g ] refl
finishes C σ {r} {s} c u a b δ f g = trans (compose[] C {σ = σ} {r} {s} {c} {u} {a} {b} δ)
  (compose-reached C {σ = σ ∘ δ} {r [ δ ]I} {s [ δ ↑I ]I} {cong (_[ δ ↑I ]I) c} {u [ δ ↑I ↑F ] refl} {a [ δ ] refl} {cong (λ v → v [ δ ↑F ] refl) b} f)

-- A composition whose parts are what the parts of another one are after a replacement, is that one after the replacement.
moved : {A : Ty Γ i} (C : Composition A) {σ : Sub Δ Γ} {r : Int Δ} {s : Int (Δ ▷I)} {c : s ≡ r [ pI ]I} {u : Tm (Δ ▷I ▷F s) (A [ σ ∘ pI ∘ pF ]T)} {a : Tm Δ (A [ σ ]T)}
  {b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl} (δ : Sub Θ Δ)
  {σ' : Sub Θ Γ} {r' : Int Θ} {s' : Int (Θ ▷I)} {c' : s' ≡ r' [ pI ]I} {u' : Tm (Θ ▷I ▷F s') (A [ σ' ∘ pI ∘ pF ]T)} {a' : Tm Θ (A [ σ' ]T)}
  {b' : a' [ pF {r = r'} ] refl ≡ u' [ sides-start c' ] refl} → σ ∘ δ ≡ σ' → r [ δ ]I ≡ r' → s [ δ ↑I ]I ≡ s' →
  (g : s [ (δ ↑I) ∘ pF {r = s'} ]I ≡ finish) (d : A [ σ' ∘ pI ∘ pF ]T ≡ A [ σ ∘ δ ∘ pI ∘ pF ]T) → u [ ((δ ↑I) ∘ pF) ,F g ] d ≡ u' →
  (e : A [ σ' ]T ≡ A [ σ ∘ δ ]T) → a [ δ ] e ≡ a' → compose C σ {r} {s} c u a b [ δ ] e ≡ compose C σ' {r'} {s'} c' u' a' b'
moved C {σ} {r} {s} {c} {u} {a} {b} δ refl refl refl g d refl e refl = compose[] C {σ = σ} {r} {s} {c} {u} {a} {b} δ
