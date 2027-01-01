module Fragment.Paths where

open import Equality
open import Fragment.Contexts

-- Paths
postulate
  Path : (A : Ty (Γ ▷I) i) → Tm Γ (A [ ⟨ start ⟩I ]T) → Tm Γ (A [ ⟨ finish ⟩I ]T) → Ty Γ i
  Path[] : {A : Ty (Γ ▷I) i} {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)} {σ : Sub Δ Γ} →
    Path A x y [ σ ]T ≡ Path (A [ σ ↑I ]T) (x [ σ ] refl) (y [ σ ] refl)
{-# REWRITE Path[] #-}

postulate
  along : {A : Ty (Γ ▷I) i} {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)} (t : Tm (Γ ▷I) A) →
    t [ ⟨ start ⟩I ] refl ≡ x → t [ ⟨ finish ⟩I ] refl ≡ y → C ≡ Path A x y → Tm Γ C
  point : {A : Ty (Γ ▷I) i} {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)} →
    Tm Γ C → C ≡ Path A x y → (r : Int Γ) → D ≡ A [ ⟨ r ⟩I ]T → Tm Γ D

  along[] : {A : Ty (Γ ▷I) i} {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)} {C : Ty Γ i} {t : Tm (Γ ▷I) A}
    {a : t [ ⟨ start ⟩I ] refl ≡ x} {b : t [ ⟨ finish ⟩I ] refl ≡ y} {e : C ≡ Path A x y} {σ : Sub Δ Γ} {X : Ty Δ i}
    {e' : X ≡ C [ σ ]T} →
    along {A = A} {x} {y} t a b e [ σ ] e' ≡
      along {A = A [ σ ↑I ]T} {x [ σ ] refl} {y [ σ ] refl} (t [ σ ↑I ] refl)
        (cong (λ x → x [ σ ] refl) a) (cong (λ y → y [ σ ] refl) b) (trans e' (cong (_[ σ ]T) e))
  point[] : {A : Ty (Γ ▷I) i} {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)} {C D : Ty Γ i} {t : Tm Γ C}
    {e : C ≡ Path A x y} {r : Int Γ} {d : D ≡ A [ ⟨ r ⟩I ]T} {σ : Sub Δ Γ} {X : Ty Δ i} {e' : X ≡ D [ σ ]T} →
    point {A = A} {x} {y} t e r d [ σ ] e' ≡
      point {A = A [ σ ↑I ]T} {x [ σ ] refl} {y [ σ ] refl} (t [ σ ] refl) (cong (_[ σ ]T) e) (r [ σ ]I)
        (trans e' (cong (_[ σ ]T) d))
  Pathβ : {A : Ty (Γ ▷I) i} {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)} {C D : Ty Γ i} {t : Tm (Γ ▷I) A}
    {a : t [ ⟨ start ⟩I ] refl ≡ x} {b : t [ ⟨ finish ⟩I ] refl ≡ y} {e e' : C ≡ Path A x y} {r : Int Γ}
    {d : D ≡ A [ ⟨ r ⟩I ]T} →
    point {A = A} {x} {y} (along {A = A} {x} {y} t a b e) e' r d ≡ t [ ⟨ r ⟩I ] d
  point-start : {A : Ty (Γ ▷I) i} {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)} {C D : Ty Γ i} {t : Tm Γ C}
    {e : C ≡ Path A x y} {d : D ≡ A [ ⟨ start ⟩I ]T} → point {A = A} {x} {y} t e start d ≡ x [ id ] d
  point-finish : {A : Ty (Γ ▷I) i} {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)} {C D : Ty Γ i} {t : Tm Γ C}
    {e : C ≡ Path A x y} {d : D ≡ A [ ⟨ finish ⟩I ]T} → point {A = A} {x} {y} t e finish d ≡ y [ id ] d
{-# REWRITE along[] point[] Pathβ point-start point-finish #-}
postulate
  Pathη : {A : Ty (Γ ▷I) i} {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)} {t : Tm Γ (Path A x y)} →
    along {A = A} {x} {y} (point (t [ pI ] refl) refl qI refl) refl refl refl ≡ t
