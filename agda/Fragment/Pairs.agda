module Fragment.Pairs where

open import Equality
open import Fragment.Contexts
open import Terms.Larger

private variable
  k : Nat

-- Pairs, where the type of the second part can depend on the first part. The two types can be in different universes too.
postulate
  Σ : (A : Ty Γ i) → Ty (Γ ▷ A) j → k ≡ larger i j → Ty Γ k
  Σ[] : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {σ : Sub Δ Γ} → Σ A B s [ σ ]T ≡ Σ (A [ σ ]T) (B [ σ ↑ ]T) s
{-# REWRITE Σ[] #-}

postulate
  pair : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} (t : Tm Γ A) → Tm Γ (B [ ⟨ t ⟩ ]T) → C ≡ Σ A B s → Tm Γ C
  part₁ : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} → Tm Γ C → C ≡ Σ A B s → D ≡ A → Tm Γ D
  pair[] : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {C : Ty Γ k} {t : Tm Γ A} {u : Tm Γ (B [ ⟨ t ⟩ ]T)} {e : C ≡ Σ A B s} {σ : Sub Δ Γ} {X : Ty Δ k}
    {e' : X ≡ C [ σ ]T} → pair {A = A} {B} {s} t u e [ σ ] e' ≡ pair {A = A [ σ ]T} {B [ σ ↑ ]T} {s} (t [ σ ] refl) (u [ σ ] refl) (trans e' (cong (_[ σ ]T) e))
  part₁[] : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {C : Ty Γ k} {D : Ty Γ i} {t : Tm Γ C} {e : C ≡ Σ A B s} {d : D ≡ A} {σ : Sub Δ Γ} {X : Ty Δ i}
    {e' : X ≡ D [ σ ]T} → part₁ {A = A} {B} {s} t e d [ σ ] e' ≡ part₁ {A = A [ σ ]T} {B [ σ ↑ ]T} {s} (t [ σ ] refl) (cong (_[ σ ]T) e) (trans e' (cong (_[ σ ]T) d))
  part₁-pair : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {C : Ty Γ k} {D : Ty Γ i} {t : Tm Γ A} {u : Tm Γ (B [ ⟨ t ⟩ ]T)} {e e' : C ≡ Σ A B s} {d : D ≡ A} →
    part₁ {A = A} {B} {s} (pair {A = A} {B} {s} t u e) e' d ≡ t [ id ] d
{-# REWRITE pair[] part₁[] part₁-pair #-}
postulate
  part₂ : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} (t : Tm Γ C) (e : C ≡ Σ A B s) → D ≡ B [ ⟨ part₁ {A = A} {B} {s} t e refl ⟩ ]T → Tm Γ D
  part₂[] : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {C : Ty Γ k} {D : Ty Γ j} {t : Tm Γ C} {e : C ≡ Σ A B s} {d : D ≡ B [ ⟨ part₁ {A = A} {B} {s} t e refl ⟩ ]T}
    {σ : Sub Δ Γ} {X : Ty Δ j} {e' : X ≡ D [ σ ]T} →
    part₂ {A = A} {B} {s} t e d [ σ ] e' ≡ part₂ {A = A [ σ ]T} {B [ σ ↑ ]T} {s} (t [ σ ] refl) (cong (_[ σ ]T) e) (trans e' (cong (_[ σ ]T) d))
  part₂-pair : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {C : Ty Γ k} {D : Ty Γ j} {t : Tm Γ A} {u : Tm Γ (B [ ⟨ t ⟩ ]T)} {e e' : C ≡ Σ A B s} {d : D ≡ B [ ⟨ t ⟩ ]T} →
    part₂ {A = A} {B} {s} (pair {A = A} {B} {s} t u e) e' d ≡ u [ id ] d
{-# REWRITE part₂[] part₂-pair #-}
postulate
  pair-parts : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ (Σ A B s)} → pair {A = A} {B} {s} (part₁ t refl refl) (part₂ t refl refl) refl ≡ t
