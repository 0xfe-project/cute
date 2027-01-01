module Fragment.Pairs where

open import Equality
open import Fragment.Contexts

-- Pairs, where the type of the second part can depend on the first part
postulate
  Σ : (A : Ty Γ i) → Ty (Γ ▷ A) i → Ty Γ i
  Σ[] : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {σ : Sub Δ Γ} → Σ A B [ σ ]T ≡ Σ (A [ σ ]T) (B [ σ ↑ ]T)
{-# REWRITE Σ[] #-}

postulate
  pair : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} (t : Tm Γ A) → Tm Γ (B [ ⟨ t ⟩ ]T) → C ≡ Σ A B → Tm Γ C
  part₁ : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} → Tm Γ C → C ≡ Σ A B → D ≡ A → Tm Γ D
  pair[] : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {C : Ty Γ i} {t : Tm Γ A} {u : Tm Γ (B [ ⟨ t ⟩ ]T)} {e : C ≡ Σ A B} {σ : Sub Δ Γ} {X : Ty Δ i}
    {e' : X ≡ C [ σ ]T} → pair {A = A} {B} t u e [ σ ] e' ≡ pair {A = A [ σ ]T} {B [ σ ↑ ]T} (t [ σ ] refl) (u [ σ ] refl) (trans e' (cong (_[ σ ]T) e))
  part₁[] : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {C D : Ty Γ i} {t : Tm Γ C} {e : C ≡ Σ A B} {d : D ≡ A} {σ : Sub Δ Γ} {X : Ty Δ i}
    {e' : X ≡ D [ σ ]T} → part₁ {A = A} {B} t e d [ σ ] e' ≡ part₁ {A = A [ σ ]T} {B [ σ ↑ ]T} (t [ σ ] refl) (cong (_[ σ ]T) e) (trans e' (cong (_[ σ ]T) d))
  part₁-pair : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {C D : Ty Γ i} {t : Tm Γ A} {u : Tm Γ (B [ ⟨ t ⟩ ]T)} {e e' : C ≡ Σ A B} {d : D ≡ A} →
    part₁ {A = A} {B} (pair {A = A} {B} t u e) e' d ≡ t [ id ] d
{-# REWRITE pair[] part₁[] part₁-pair #-}
postulate
  part₂ : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} (t : Tm Γ C) (e : C ≡ Σ A B) → D ≡ B [ ⟨ part₁ {A = A} {B} t e refl ⟩ ]T → Tm Γ D
  part₂[] : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {C D : Ty Γ i} {t : Tm Γ C} {e : C ≡ Σ A B} {d : D ≡ B [ ⟨ part₁ {A = A} {B} t e refl ⟩ ]T}
    {σ : Sub Δ Γ} {X : Ty Δ i} {e' : X ≡ D [ σ ]T} →
    part₂ {A = A} {B} t e d [ σ ] e' ≡ part₂ {A = A [ σ ]T} {B [ σ ↑ ]T} (t [ σ ] refl) (cong (_[ σ ]T) e) (trans e' (cong (_[ σ ]T) d))
  part₂-pair : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {C D : Ty Γ i} {t : Tm Γ A} {u : Tm Γ (B [ ⟨ t ⟩ ]T)} {e e' : C ≡ Σ A B} {d : D ≡ B [ ⟨ t ⟩ ]T} →
    part₂ {A = A} {B} (pair {A = A} {B} t u e) e' d ≡ u [ id ] d
{-# REWRITE part₂[] part₂-pair #-}
postulate
  pair-parts : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {t : Tm Γ (Σ A B)} → pair {A = A} {B} (part₁ t refl refl) (part₂ t refl refl) refl ≡ t
