module Syntax.Sums where

open import Equality
open import Syntax.Contexts

-- Sums, whose elements come from the first type or from the second
postulate
  Sum : Ty Γ i → Ty Γ i → Ty Γ i
  Sum[] : {A B : Ty Γ i} {σ : Sub Δ Γ} → Sum A B [ σ ]T ≡ Sum (A [ σ ]T) (B [ σ ]T)
{-# REWRITE Sum[] #-}

postulate
  inl : {A B : Ty Γ i} → Tm Γ A → C ≡ Sum A B → Tm Γ C
  inr : {A B : Ty Γ i} → Tm Γ B → C ≡ Sum A B → Tm Γ C
  inl[] : {A B C : Ty Γ i} {t : Tm Γ A} {e : C ≡ Sum A B} {σ : Sub Δ Γ} {X : Ty Δ i} {e' : X ≡ C [ σ ]T} →
    inl {A = A} {B} t e [ σ ] e' ≡ inl {A = A [ σ ]T} {B [ σ ]T} (t [ σ ] refl) (trans e' (cong (_[ σ ]T) e))
  inr[] : {A B C : Ty Γ i} {t : Tm Γ B} {e : C ≡ Sum A B} {σ : Sub Δ Γ} {X : Ty Δ i} {e' : X ≡ C [ σ ]T} →
    inr {A = A} {B} t e [ σ ] e' ≡ inr {A = A [ σ ]T} {B [ σ ]T} (t [ σ ] refl) (trans e' (cong (_[ σ ]T) e))
{-# REWRITE inl[] inr[] #-}

to-inl : {A B : Ty Γ i} → Sub (Γ ▷ A) (Γ ▷ Sum A B)
to-inl {A = A} {B} = p , inl {A = A [ p ]T} {B [ p ]T} (q refl) refl [ refl ]

to-inr : {A B : Ty Γ i} → Sub (Γ ▷ B) (Γ ▷ Sum A B)
to-inr {A = A} {B} = p , inr {A = A [ p ]T} {B [ p ]T} (q refl) refl [ refl ]

postulate
  cases : {A B : Ty Γ i} (P : Ty (Γ ▷ Sum A B) j) → Tm (Γ ▷ A) (P [ to-inl ]T) → Tm (Γ ▷ B) (P [ to-inr ]T) → (u : Tm Γ (Sum A B)) → D ≡ P [ ⟨ u ⟩ ]T → Tm Γ D
  cases[] : {A B : Ty Γ i} {P : Ty (Γ ▷ Sum A B) j} {l : Tm (Γ ▷ A) (P [ to-inl ]T)} {r : Tm (Γ ▷ B) (P [ to-inr ]T)} {u : Tm Γ (Sum A B)}
    {D : Ty Γ j} {d : D ≡ P [ ⟨ u ⟩ ]T} {σ : Sub Δ Γ} {X : Ty Δ j} {e : X ≡ D [ σ ]T} →
    cases {A = A} {B} P l r u d [ σ ] e ≡
      cases {A = A [ σ ]T} {B [ σ ]T} (P [ σ ↑ ]T) (l [ σ ↑ ] refl) (r [ σ ↑ ] refl) (u [ σ ] refl) (trans e (cong (_[ σ ]T) d))
  cases-inl : {A B : Ty Γ i} {P : Ty (Γ ▷ Sum A B) j} {l : Tm (Γ ▷ A) (P [ to-inl ]T)} {r : Tm (Γ ▷ B) (P [ to-inr ]T)} {t : Tm Γ A}
    {D : Ty Γ j} {a : Sum A B ≡ Sum A B} {d : D ≡ P [ ⟨ inl t refl ⟩ ]T} → cases {A = A} {B} P l r (inl t a) d ≡ l [ ⟨ t ⟩ ] d
  cases-inr : {A B : Ty Γ i} {P : Ty (Γ ▷ Sum A B) j} {l : Tm (Γ ▷ A) (P [ to-inl ]T)} {r : Tm (Γ ▷ B) (P [ to-inr ]T)} {t : Tm Γ B}
    {D : Ty Γ j} {a : Sum A B ≡ Sum A B} {d : D ≡ P [ ⟨ inr t refl ⟩ ]T} → cases {A = A} {B} P l r (inr t a) d ≡ r [ ⟨ t ⟩ ] d
{-# REWRITE cases[] cases-inl cases-inr #-}
