module Fragment.Universes where

open import Equality
open import Fragment.Contexts

-- Universes
postulate
  U : (i : Nat) → Ty Γ (suc i)
  U[] : {σ : Sub Δ Γ} → U i [ σ ]T ≡ U i
{-# REWRITE U[] #-}

postulate
  El : Tm Γ (U i) → Ty Γ i
  El[] : {a : Tm Γ (U i)} {σ : Sub Δ Γ} → El a [ σ ]T ≡ El (a [ σ ] refl)
{-# REWRITE El[] #-}

postulate
  code : Ty Γ i → X ≡ U i → Tm Γ X
  code[] : {A : Ty Γ i} {X : Ty Γ (suc i)} {e : X ≡ U i} {σ : Sub Δ Γ} {Y : Ty Δ (suc i)} {e' : Y ≡ X [ σ ]T} →
    code A e [ σ ] e' ≡ code (A [ σ ]T) (trans e' (cong (_[ σ ]T) e))
  Elcode : {A : Ty Γ i} {e : U i ≡ U i} → El (code A e) ≡ A
  codeEl : {a : Tm Γ (U i)} {X : Ty Γ (suc i)} {e : X ≡ U i} → code (El a) e ≡ a [ id ] e
{-# REWRITE code[] Elcode codeEl #-}

-- Types can be raised to the next universe.
postulate
  Up : Ty Γ i → Ty Γ (suc i)
  Up[] : {A : Ty Γ i} {σ : Sub Δ Γ} → Up A [ σ ]T ≡ Up (A [ σ ]T)
{-# REWRITE Up[] #-}

postulate
  raise : {A : Ty Γ i} → Tm Γ A → X ≡ Up A → Tm Γ X
  lower : {A D : Ty Γ i} → Tm Γ X → X ≡ Up A → D ≡ A → Tm Γ D
  raise[] : {A : Ty Γ i} {t : Tm Γ A} {X : Ty Γ (suc i)} {e : X ≡ Up A} {σ : Sub Δ Γ} {Y : Ty Δ (suc i)} {e' : Y ≡ X [ σ ]T} →
    raise {A = A} t e [ σ ] e' ≡ raise (t [ σ ] refl) (trans e' (cong (_[ σ ]T) e))
  lower[] : {A D : Ty Γ i} {X : Ty Γ (suc i)} {t : Tm Γ X} {e : X ≡ Up A} {d : D ≡ A} {σ : Sub Δ Γ} {Y : Ty Δ i} {e' : Y ≡ D [ σ ]T} →
    lower {A = A} t e d [ σ ] e' ≡ lower (t [ σ ] refl) (cong (_[ σ ]T) e) (trans e' (cong (_[ σ ]T) d))
  Upβ : {A D : Ty Γ i} {t : Tm Γ A} {X : Ty Γ (suc i)} {e e' : X ≡ Up A} {d : D ≡ A} →
    lower {A = A} (raise {A = A} t e) e' d ≡ t [ id ] d
  Upη : {A D : Ty Γ i} {X Y : Ty Γ (suc i)} {t : Tm Γ X} {e : X ≡ Up A} {d : D ≡ A} {e' : Y ≡ Up D} →
    raise (lower {A = A} t e d) e' ≡ t [ id ] trans e' (trans (cong Up d) (sym e))
{-# REWRITE raise[] lower[] Upβ Upη #-}
