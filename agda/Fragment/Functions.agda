module Fragment.Functions where

open import Equality
open import Fragment.Contexts
open import Terms.Larger

private variable
  k : Nat

-- Functions. The two parts of the type can be in different universes, and the type is in the larger one.
postulate
  Π : (A : Ty Γ i) → Ty (Γ ▷ A) j → k ≡ larger i j → Ty Γ k
  Π[] : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {σ : Sub Δ Γ} → Π A B s [ σ ]T ≡ Π (A [ σ ]T) (B [ σ ↑ ]T) s
{-# REWRITE Π[] #-}

postulate
  lam : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} → Tm (Γ ▷ A) B → C ≡ Π A B s → Tm Γ C
  app : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} → Tm Γ C → C ≡ Π A B s → (u : Tm Γ A) → D ≡ B [ ⟨ u ⟩ ]T → Tm Γ D

  lam[] : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {C : Ty Γ k} {t : Tm (Γ ▷ A) B} {e : C ≡ Π A B s} {σ : Sub Δ Γ} {X : Ty Δ k}
    {e' : X ≡ C [ σ ]T} → lam {A = A} {B = B} {s} t e [ σ ] e' ≡ lam (t [ σ ↑ ] refl) (trans e' (cong (_[ σ ]T) e))
  app[] : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {C : Ty Γ k} {D : Ty Γ j} {t : Tm Γ C} {e : C ≡ Π A B s} {u : Tm Γ A} {d : D ≡ B [ ⟨ u ⟩ ]T}
    {σ : Sub Δ Γ} {X : Ty Δ j} {e' : X ≡ D [ σ ]T} →
    app {A = A} {B = B} {s} t e u d [ σ ] e' ≡
      app {A = A [ σ ]T} {B = B [ σ ↑ ]T} {s} (t [ σ ] refl) (cong (_[ σ ]T) e) (u [ σ ] refl) (trans e' (cong (_[ σ ]T) d))
  Πβ : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {C : Ty Γ k} {D : Ty Γ j} {t : Tm (Γ ▷ A) B} {e e' : C ≡ Π A B s} {u : Tm Γ A} {d : D ≡ B [ ⟨ u ⟩ ]T} →
    app {A = A} {B = B} {s} (lam {A = A} {B = B} {s} t e) e' u d ≡ t [ ⟨ u ⟩ ] d
{-# REWRITE lam[] app[] Πβ #-}
postulate
  Πη : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ (Π A B s)} → lam (app (t [ p ] refl) refl (q refl) refl) refl ≡ t
