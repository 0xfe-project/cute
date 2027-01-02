module Terms.Between where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Functions
open import Syntax.Pairs
open import Syntax.Paths
open import Terms.Equivalences

-- Paths between two elements of one type, known only by their laws
opaque
  Between : (A : Ty Γ i) → Tm Γ A → Tm Γ A → Ty Γ i
  Between A x y = Path (A [ pI ]T) x y

  Between-is : (A : Ty Γ i) (x y : Tm Γ A) → Between A x y ≡ Path (A [ pI ]T) x y
  Between-is A x y = refl

  Between[] : {A : Ty Γ i} {x y : Tm Γ A} {σ : Sub Δ Γ} → Between A x y [ σ ]T ≡ Between (A [ σ ]T) (x [ σ ] refl) (y [ σ ] refl)
  Between[] = refl
{-# REWRITE Between[] #-}

opaque
  unfolding Between

  -- The place k of a path
  at : {A : Ty Γ i} {x y : Tm Γ A} → Tm Γ C → C ≡ Between A x y → Int Γ → D ≡ A → Tm Γ D
  at {A = A} {x} {y} t e k d = point {A = A [ pI ]T} {x} {y} t e k d

  line-to-path : {A : Ty Γ i} {x y : Tm Γ A} (l : Tm (Γ ▷I) (A [ pI ]T)) → l [ ⟨ start ⟩I ] refl ≡ x → l [ ⟨ finish ⟩I ] refl ≡ y → C ≡ Between A x y → Tm Γ C
  line-to-path {A = A} {x} {y} l a b e = along {A = A [ pI ]T} {x} {y} l a b e

  at-start : {A : Ty Γ i} {x y : Tm Γ A} {C D : Ty Γ i} {t : Tm Γ C} {e : C ≡ Between A x y} {d : D ≡ A} → at {A = A} {x} {y} t e start d ≡ x [ id ] d
  at-start = refl

  at-finish : {A : Ty Γ i} {x y : Tm Γ A} {C D : Ty Γ i} {t : Tm Γ C} {e : C ≡ Between A x y} {d : D ≡ A} → at {A = A} {x} {y} t e finish d ≡ y [ id ] d
  at-finish = refl

  at-line : {A : Ty Γ i} {x y : Tm Γ A} {C D : Ty Γ i} {l : Tm (Γ ▷I) (A [ pI ]T)} {a : l [ ⟨ start ⟩I ] refl ≡ x} {b : l [ ⟨ finish ⟩I ] refl ≡ y} {e e' : C ≡ Between A x y} {k : Int Γ} {d : D ≡ A} →
    at {A = A} {x} {y} (line-to-path {A = A} {x} {y} l a b e) e' k d ≡ l [ ⟨ k ⟩I ] d
  at-line = refl

  at[] : {A : Ty Γ i} {x y : Tm Γ A} {C D : Ty Γ i} {t : Tm Γ C} {e : C ≡ Between A x y} {k : Int Γ} {d : D ≡ A} {σ : Sub Δ Γ} {X : Ty Δ i} {e' : X ≡ D [ σ ]T} →
    at {A = A} {x} {y} t e k d [ σ ] e' ≡ at {A = A [ σ ]T} {x [ σ ] refl} {y [ σ ] refl} (t [ σ ] refl) (cong (_[ σ ]T) e) (k [ σ ]I) (trans e' (cong (_[ σ ]T) d))
  at[] = refl

  line-to-path[] : {A : Ty Γ i} {x y : Tm Γ A} {C : Ty Γ i} {l : Tm (Γ ▷I) (A [ pI ]T)} {a : l [ ⟨ start ⟩I ] refl ≡ x} {b : l [ ⟨ finish ⟩I ] refl ≡ y} {e : C ≡ Between A x y} {σ : Sub Δ Γ} {X : Ty Δ i} {e' : X ≡ C [ σ ]T} →
    line-to-path {A = A} {x} {y} l a b e [ σ ] e' ≡
    line-to-path {A = A [ σ ]T} {x [ σ ] refl} {y [ σ ] refl} (l [ σ ↑I ] refl) (cong (λ x → x [ σ ] refl) a) (cong (λ y → y [ σ ] refl) b) (trans e' (cong (_[ σ ]T) e))
  line-to-path[] = refl
{-# REWRITE at-start at-finish at-line at[] line-to-path[] #-}

opaque
  -- Every element has a path from c.
  Contracts : (F : Ty Γ i) → Tm Γ F → Ty Γ i
  Contracts F c = Π F (Between (F [ p ]T) (c [ p ] refl) (q refl))

  Contracts[] : {F : Ty Γ i} {c : Tm Γ F} {σ : Sub Δ Γ} → Contracts F c [ σ ]T ≡ Contracts (F [ σ ]T) (c [ σ ] refl)
  Contracts[] = refl
{-# REWRITE Contracts[] #-}

opaque
  unfolding Contracts

  -- The path to z
  path-to : {F : Ty Γ i} {c : Tm Γ F} → Tm Γ C → C ≡ Contracts F c → (z : Tm Γ F) → D ≡ Between F c z → Tm Γ D
  path-to {F = F} {c} s e z d = app {A = F} {Between (F [ p ]T) (c [ p ] refl) (q refl)} s e z d

  path-to[] : {F : Ty Γ i} {c : Tm Γ F} {C D : Ty Γ i} {s : Tm Γ C} {e : C ≡ Contracts F c} {z : Tm Γ F} {d : D ≡ Between F c z} {σ : Sub Δ Γ} {X : Ty Δ i} {e' : X ≡ D [ σ ]T} →
    path-to {F = F} {c} s e z d [ σ ] e' ≡ path-to {F = F [ σ ]T} {c [ σ ] refl} (s [ σ ] refl) (cong (_[ σ ]T) e) (z [ σ ] refl) (trans e' (cong (_[ σ ]T) d))
  path-to[] = refl
{-# REWRITE path-to[] #-}

opaque
  unfolding Between Contracts

  Fibre-by : (T B : Ty Γ i) (f : Tm Γ (Arrow T B)) (y : Tm Γ B) → Fibre T B f y ≡ Σ T (Between (B [ p ]T) (call {T = T [ p ]T} {B [ p ]T} (f [ p ] refl) (q refl)) (y [ p ] refl))
  Fibre-by T B f y = Fibre-is T B f y

  Single-by : (F : Ty Γ i) → Single F ≡ Σ F (Contracts (F [ p ]T) (q refl))
  Single-by F = Single-is F
