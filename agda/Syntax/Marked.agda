module Syntax.Marked where

open import Equality
open import Syntax.Contexts

private variable
  m : Nat

-- A type can be marked with a number. It keeps its elements. Two marked types are only equal if the numbers are.
-- So a type that is moved to a larger universe can say which universe it came from.
postulate
  Marked : Nat → Ty Γ i → Ty Γ i
  Marked[] : {A : Ty Γ i} {σ : Sub Δ Γ} → Marked m A [ σ ]T ≡ Marked m (A [ σ ]T)
{-# REWRITE Marked[] #-}

postulate
  mark : {A : Ty Γ i} → Tm Γ A → X ≡ Marked m A → Tm Γ X
  unmark : {A D : Ty Γ i} → Tm Γ X → X ≡ Marked m A → D ≡ A → Tm Γ D
  mark[] : {A : Ty Γ i} {t : Tm Γ A} {X : Ty Γ i} {e : X ≡ Marked m A} {σ : Sub Δ Γ} {Y : Ty Δ i} {e' : Y ≡ X [ σ ]T} →
    mark {A = A} t e [ σ ] e' ≡ mark (t [ σ ] refl) (trans e' (cong (_[ σ ]T) e))
  unmark[] : {A D : Ty Γ i} {X : Ty Γ i} {t : Tm Γ X} {e : X ≡ Marked m A} {d : D ≡ A} {σ : Sub Δ Γ} {Y : Ty Δ i} {e' : Y ≡ D [ σ ]T} →
    unmark {A = A} t e d [ σ ] e' ≡ unmark (t [ σ ] refl) (cong (_[ σ ]T) e) (trans e' (cong (_[ σ ]T) d))
  Markedβ : {A D : Ty Γ i} {t : Tm Γ A} {X : Ty Γ i} {e e' : X ≡ Marked m A} {d : D ≡ A} →
    unmark {A = A} (mark {A = A} t e) e' d ≡ t [ id ] d
  Markedη : {A D : Ty Γ i} {X Y : Ty Γ i} {t : Tm Γ X} {e : X ≡ Marked m A} {d : D ≡ A} {e' : Y ≡ Marked m D} →
    mark (unmark {A = A} t e d) e' ≡ t [ id ] trans e' (trans (cong (Marked m) d) (sym e))
{-# REWRITE mark[] unmark[] Markedβ Markedη #-}
