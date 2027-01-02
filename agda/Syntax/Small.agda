module Syntax.Small where

open import Equality
open import Syntax.Contexts

-- The empty type
postulate
  Empty : Ty Γ zero
  Empty[] : {σ : Sub Δ Γ} → Empty [ σ ]T ≡ Empty
{-# REWRITE Empty[] #-}

postulate
  no-case : (P : Ty (Γ ▷ Empty) j) (u : Tm Γ Empty) → D ≡ P [ ⟨ u ⟩ ]T → Tm Γ D
  no-case[] : {P : Ty (Γ ▷ Empty) j} {u : Tm Γ Empty} {D : Ty Γ j} {d : D ≡ P [ ⟨ u ⟩ ]T} {σ : Sub Δ Γ} {X : Ty Δ j} {e : X ≡ D [ σ ]T} →
    no-case P u d [ σ ] e ≡ no-case (P [ σ ↑ ]T) (u [ σ ] refl) (trans e (cong (_[ σ ]T) d))
{-# REWRITE no-case[] #-}

-- The type with one element
postulate
  Unit : Ty Γ zero
  Unit[] : {σ : Sub Δ Γ} → Unit [ σ ]T ≡ Unit
{-# REWRITE Unit[] #-}

postulate
  unit : X ≡ Unit → Tm Γ X
  unit[] : {X : Ty Γ zero} {Y : Ty Δ zero} {e : X ≡ Unit} {σ : Sub Δ Γ} {e' : Y ≡ X [ σ ]T} → unit e [ σ ] e' ≡ unit (trans e' (cong (_[ σ ]T) e))
{-# REWRITE unit[] #-}

postulate
  one-case : (P : Ty (Γ ▷ Unit) j) → Tm Γ (P [ ⟨ unit refl ⟩ ]T) → (u : Tm Γ Unit) → D ≡ P [ ⟨ u ⟩ ]T → Tm Γ D
  one-case[] : {P : Ty (Γ ▷ Unit) j} {t : Tm Γ (P [ ⟨ unit refl ⟩ ]T)} {u : Tm Γ Unit} {D : Ty Γ j} {d : D ≡ P [ ⟨ u ⟩ ]T} {σ : Sub Δ Γ} {X : Ty Δ j} {e : X ≡ D [ σ ]T} →
    one-case P t u d [ σ ] e ≡ one-case (P [ σ ↑ ]T) (t [ σ ] refl) (u [ σ ] refl) (trans e (cong (_[ σ ]T) d))
  one-case-unit : {P : Ty (Γ ▷ Unit) j} {t : Tm Γ (P [ ⟨ unit refl ⟩ ]T)} {D : Ty Γ j} {a : Unit ≡ Unit} {d : D ≡ P [ ⟨ unit refl ⟩ ]T} →
    one-case P t (unit a) d ≡ t [ id ] d
{-# REWRITE one-case[] one-case-unit #-}
