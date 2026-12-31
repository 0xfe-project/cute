module Composition.Functions where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Functions
open import Composition

-- Functions are composed at every argument. The type P stands for the type of functions, so that it stays short.
module Functions {Γ : Con} {i : Nat} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {P : Ty Γ i} (function : P ≡ Π A B) (C : Composition B) where

  -- What a function is at an argument
  at : ∀ {Δ} (σ : Sub Δ Γ) → Tm Δ (P [ σ ]T) → (v : Tm Δ (A [ σ ]T)) → Tm Δ (B [ σ , v [ refl ] ]T)
  at σ t v = app {A = A [ σ ]T} {B [ σ ↑ ]T} t (cong (_[ σ ]T) function) v refl

  module At {Δ} (σ : Sub Δ Γ) {r : Int Δ} {s : Int (Δ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Δ ▷I ▷F s) (P [ σ ∘ pI ∘ pF ]T)) (a : Tm Δ (P [ σ ]T))
      (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl) where
    sides : Tm (Δ ▷ A [ σ ]T ▷I ▷F s [ p ↑I ]I) (B [ (σ ↑) ∘ pI ∘ pF ]T)
    sides = at (σ ∘ p ∘ pI ∘ pF) (u [ p ↑I ↑F ] refl) (q refl [ pI ∘ pF ] refl)

    base : Tm (Δ ▷ A [ σ ]T) (B [ σ ↑ ]T)
    base = at (σ ∘ p) (a [ p ] refl) (q refl)

    meet : base [ pF {r = r [ p ]I} ] refl ≡ sides [ sides-start {r = r [ p ]I} (cong (_[ p ↑I ]I) c) ] refl
    meet = cong (λ v → at (σ ∘ p ∘ pF) (v [ p ↑F ] refl) (q refl [ pF ] refl)) b

    composed : Tm Δ (P [ σ ]T)
    composed = lam (compose C (σ ↑) {r [ p ]I} {s [ p ↑I ]I} (cong (_[ p ↑I ]I) c) sides base meet) (cong (_[ σ ]T) function)

  -- A function is given by what it is at every argument.
  whole : ∀ {Δ} {Q D : Ty Δ i} {E : Ty (Δ ▷ D) i} (h : Q ≡ Π D E) (t : Tm Δ Q) →
    lam {A = D} {E} (app {A = D [ p ]T} {E [ p ↑ ]T} (t [ p ] refl) (cong (_[ p ]T) h) (q refl) refl) h ≡ t
  whole refl t = Πη

  module _ {Δ} {σ : Sub Δ Γ} {r : Int Δ} {s : Int (Δ ▷I)} {c : s ≡ r [ pI ]I} {u : Tm (Δ ▷I ▷F s) (P [ σ ∘ pI ∘ pF ]T)} {a : Tm Δ (P [ σ ]T)}
      {b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl} where
    private module H = At σ {r} {s} c u a b

    replaced : ∀ {Θ} (δ : Sub Θ Δ) → H.composed [ δ ] refl ≡
      At.composed (σ ∘ δ) {r [ δ ]I} {s [ δ ↑I ]I} (cong (_[ δ ↑I ]I) c) (u [ δ ↑I ↑F ] refl) (a [ δ ] refl) (cong (λ v → v [ δ ↑F ] refl) b)
    replaced δ = cong (λ t → lam {A = A [ σ ∘ δ ]T} {B [ (σ ∘ δ) ↑ ]T} t (cong (_[ σ ∘ δ ]T) function))
      (compose[] C {σ = σ ↑} {r [ p ]I} {s [ p ↑I ]I} {cong (_[ p ↑I ]I) c} {H.sides} {H.base} {H.meet} (δ ↑))

    reached : (f : r ≡ finish) → H.composed ≡ u [ sides-finish c f ] refl
    reached f = trans (cong (λ t → lam {A = A [ σ ]T} {B [ σ ↑ ]T} t (cong (_[ σ ]T) function))
        (compose-reached C {σ = σ ↑} {r [ p ]I} {s [ p ↑I ]I} {cong (_[ p ↑I ]I) c} {H.sides} {H.base} {H.meet} (cong (_[ p ]I) f)))
      (whole (cong (_[ σ ]T) function) (u [ sides-finish c f ] refl))

functions : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {P : Ty Γ i} → P ≡ Π A B → Composition B → Composition P
functions {A = A} {B} {P} function C = record { compose = λ σ {r} {s} → At.composed σ {r} {s}
    ; compose[] = λ {_} {_} {σ} {r} {s} {c} {u} {a} {b} → replaced {σ = σ} {r} {s} {c} {u} {a} {b}
    ; compose-reached = λ {_} {σ} {r} {s} {c} {u} {a} {b} → reached {σ = σ} {r} {s} {c} {u} {a} {b} }
  where
  open Functions {A = A} {B} {P} function C
