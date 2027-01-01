module Fragment.Functions where

open import Equality
open import Fragment.Contexts

-- Functions
postulate
  Π : (A : Ty Γ i) → Ty (Γ ▷ A) i → Ty Γ i
  Π[] : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {σ : Sub Δ Γ} → Π A B [ σ ]T ≡ Π (A [ σ ]T) (B [ σ ↑ ]T)
{-# REWRITE Π[] #-}

postulate
  lam : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} → Tm (Γ ▷ A) B → C ≡ Π A B → Tm Γ C
  app : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} → Tm Γ C → C ≡ Π A B → (u : Tm Γ A) → D ≡ B [ ⟨ u ⟩ ]T → Tm Γ D

  lam[] : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {C : Ty Γ i} {t : Tm (Γ ▷ A) B} {e : C ≡ Π A B} {σ : Sub Δ Γ} {X : Ty Δ i}
    {e' : X ≡ C [ σ ]T} → lam {A = A} {B = B} t e [ σ ] e' ≡ lam (t [ σ ↑ ] refl) (trans e' (cong (_[ σ ]T) e))
  app[] : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {C D : Ty Γ i} {t : Tm Γ C} {e : C ≡ Π A B} {u : Tm Γ A} {d : D ≡ B [ ⟨ u ⟩ ]T}
    {σ : Sub Δ Γ} {X : Ty Δ i} {e' : X ≡ D [ σ ]T} →
    app {A = A} {B = B} t e u d [ σ ] e' ≡
      app {A = A [ σ ]T} {B = B [ σ ↑ ]T} (t [ σ ] refl) (cong (_[ σ ]T) e) (u [ σ ] refl) (trans e' (cong (_[ σ ]T) d))
  Πβ : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {C D : Ty Γ i} {t : Tm (Γ ▷ A) B} {e e' : C ≡ Π A B} {u : Tm Γ A} {d : D ≡ B [ ⟨ u ⟩ ]T} →
    app {A = A} {B = B} (lam {A = A} {B = B} t e) e' u d ≡ t [ ⟨ u ⟩ ] d
{-# REWRITE lam[] app[] Πβ #-}
postulate
  Πη : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {t : Tm Γ (Π A B)} → lam (app (t [ p ] refl) refl (q refl) refl) refl ≡ t
