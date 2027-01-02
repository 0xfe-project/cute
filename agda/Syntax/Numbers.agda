module Syntax.Numbers where

open import Equality
open import Syntax.Contexts

-- Natural numbers
postulate
  ℕ : Ty Γ zero
  ℕ[] : {σ : Sub Δ Γ} → ℕ [ σ ]T ≡ ℕ
{-# REWRITE ℕ[] #-}

postulate
  ze : X ≡ ℕ → Tm Γ X
  su : Tm Γ ℕ → X ≡ ℕ → Tm Γ X
  ze[] : {X : Ty Γ zero} {Y : Ty Δ zero} {e : X ≡ ℕ} {σ : Sub Δ Γ} {e' : Y ≡ X [ σ ]T} →
    ze e [ σ ] e' ≡ ze (trans e' (cong (_[ σ ]T) e))
  su[] : {X : Ty Γ zero} {Y : Ty Δ zero} {n : Tm Γ ℕ} {e : X ≡ ℕ} {σ : Sub Δ Γ} {e' : Y ≡ X [ σ ]T} →
    su n e [ σ ] e' ≡ su (n [ σ ] refl) (trans e' (cong (_[ σ ]T) e))
{-# REWRITE ze[] su[] #-}

next : Sub (Γ ▷ ℕ ▷ A) (Γ ▷ ℕ)
next = (p ∘ p) , su (q refl [ p ] refl) refl [ refl ]

postulate
  rec : (P : Ty (Γ ▷ ℕ) i) → Tm Γ (P [ ⟨ ze refl ⟩ ]T) → Tm (Γ ▷ ℕ ▷ P) (P [ next ]T) → (n : Tm Γ ℕ) →
    D ≡ P [ ⟨ n ⟩ ]T → Tm Γ D
  rec[] : {P : Ty (Γ ▷ ℕ) i} {z : Tm Γ (P [ ⟨ ze refl ⟩ ]T)} {s : Tm (Γ ▷ ℕ ▷ P) (P [ next ]T)} {n : Tm Γ ℕ}
    {D : Ty Γ i} {d : D ≡ P [ ⟨ n ⟩ ]T} {σ : Sub Δ Γ} {X : Ty Δ i} {e : X ≡ D [ σ ]T} →
    rec P z s n d [ σ ] e ≡
      rec (P [ σ ↑ ]T) (z [ σ ] refl) (s [ σ ↑ ↑ ] refl) (n [ σ ] refl) (trans e (cong (_[ σ ]T) d))
  recze : {P : Ty (Γ ▷ ℕ) i} {z : Tm Γ (P [ ⟨ ze refl ⟩ ]T)} {s : Tm (Γ ▷ ℕ ▷ P) (P [ next ]T)}
    {D : Ty Γ i} {a : ℕ ≡ ℕ} {d : D ≡ P [ ⟨ ze refl ⟩ ]T} → rec P z s (ze a) d ≡ z [ id ] d
  recsu : {P : Ty (Γ ▷ ℕ) i} {z : Tm Γ (P [ ⟨ ze refl ⟩ ]T)} {s : Tm (Γ ▷ ℕ ▷ P) (P [ next ]T)} {n : Tm Γ ℕ}
    {D : Ty Γ i} {a : ℕ ≡ ℕ} {d : D ≡ P [ ⟨ su n refl ⟩ ]T} →
    rec P z s (su n a) d ≡ s [ ⟨ n ⟩ , rec P z s n refl [ refl ] ] d
{-# REWRITE rec[] recze recsu #-}
