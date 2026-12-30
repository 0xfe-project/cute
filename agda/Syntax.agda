module Syntax where

open import Equality
open import Agda.Builtin.Nat public using (Nat; zero; suc)

infixl 5 _▷_ _▷I
infixl 5 _,_[_] _,I_
infixr 7 _∘_
infixl 8 _[_]T _[_]_ _[_]I

postulate
  Con : Set
  Sub : Con → Con → Set
  Ty  : Con → Nat → Set
  Tm  : (Γ : Con) {i : Nat} → Ty Γ i → Set
  Int : Con → Set

variable
  i j : Nat
  Γ Δ Θ Ξ : Con
  A B C D X Y : Ty Γ i

-- Substitutions. A term constructor gives a term of any type that is equal to the expected one.
postulate
  id   : Sub Γ Γ
  _∘_  : Sub Δ Γ → Sub Θ Δ → Sub Θ Γ
  _[_]T : Ty Γ i → Sub Δ Γ → Ty Δ i
  _[_]_ : Tm Γ A → (σ : Sub Δ Γ) → B ≡ A [ σ ]T → Tm Δ B
  _[_]I : Int Γ → Sub Δ Γ → Int Δ

  ass : {σ : Sub Δ Γ} {δ : Sub Θ Δ} {ν : Sub Ξ Θ} → (σ ∘ δ) ∘ ν ≡ σ ∘ (δ ∘ ν)
  idl : {σ : Sub Δ Γ} → id ∘ σ ≡ σ
  idr : {σ : Sub Δ Γ} → σ ∘ id ≡ σ
  [id]T : {A : Ty Γ i} → A [ id ]T ≡ A
  [∘]T : {A : Ty Γ i} {σ : Sub Δ Γ} {δ : Sub Θ Δ} → A [ σ ]T [ δ ]T ≡ A [ σ ∘ δ ]T
  [id]I : {r : Int Γ} → r [ id ]I ≡ r
  [∘]I : {r : Int Γ} {σ : Sub Δ Γ} {δ : Sub Θ Δ} → r [ σ ]I [ δ ]I ≡ r [ σ ∘ δ ]I
{-# REWRITE ass idl idr [id]T [∘]T [id]I [∘]I #-}

through : (A : Ty Γ i) {X : Ty Δ i} {Y : Ty Θ i} (σ : Sub Δ Γ) (δ : Sub Θ Δ) →
  Y ≡ X [ δ ]T → X ≡ A [ σ ]T → Y ≡ A [ σ ∘ δ ]T
through A σ δ refl refl = refl

postulate
  [id]t : {t : Tm Γ A} {e : A ≡ A} → t [ id ] e ≡ t
  [∘]t : {A : Ty Γ i} {X : Ty Δ i} {Y : Ty Θ i} {t : Tm Γ A} {σ : Sub Δ Γ} {δ : Sub Θ Δ}
    {e : X ≡ A [ σ ]T} {e' : Y ≡ X [ δ ]T} → (t [ σ ] e) [ δ ] e' ≡ t [ σ ∘ δ ] through A σ δ e' e
{-# REWRITE [id]t [∘]t #-}

-- Contexts
postulate
  ◇ : Con
  ε : Sub Γ ◇
  ε∘ : {σ : Sub Δ Γ} → ε ∘ σ ≡ ε
  ◇η : {σ : Sub Γ ◇} → σ ≡ ε
{-# REWRITE ε∘ #-}

postulate
  _▷_ : (Γ : Con) → Ty Γ i → Con
  p : {A : Ty Γ i} → Sub (Γ ▷ A) Γ
  q : {A : Ty Γ i} {X : Ty (Γ ▷ A) i} → X ≡ A [ p ]T → Tm (Γ ▷ A) X
  _,_[_] : {A : Ty Γ i} (σ : Sub Δ Γ) {X : Ty Δ i} → Tm Δ X → X ≡ A [ σ ]T → Sub Δ (Γ ▷ A)

  ,∘ : {A : Ty Γ i} {σ : Sub Δ Γ} {X : Ty Δ i} {t : Tm Δ X} {e : X ≡ A [ σ ]T} {δ : Sub Θ Δ} →
    _,_[_] {A = A} σ t e ∘ δ ≡ (σ ∘ δ) , t [ δ ] refl [ cong (_[ δ ]T) e ]
  p∘ : {A : Ty Γ i} {σ : Sub Δ Γ} {X : Ty Δ i} {t : Tm Δ X} {e : X ≡ A [ σ ]T} → p ∘ (_,_[_] {A = A} σ t e) ≡ σ
{-# REWRITE ,∘ p∘ #-}

newest : (A : Ty Γ i) {X : Ty (Γ ▷ A) i} {Y Z : Ty Δ i} (σ : Sub Δ Γ) (t : Tm Δ Z) (e : Z ≡ A [ σ ]T) →
  X ≡ A [ p ]T → Y ≡ X [ _,_[_] {A = A} σ t e ]T → Y ≡ Z
newest A σ t e refl refl = sym e

postulate
  q[] : {A : Ty Γ i} {X : Ty (Γ ▷ A) i} {σ : Sub Δ Γ} {Y Z : Ty Δ i} {t : Tm Δ Z} {e : Z ≡ A [ σ ]T}
    {a : X ≡ A [ p ]T} {b : Y ≡ X [ _,_[_] {A = A} σ t e ]T} →
    q {A = A} a [ _,_[_] {A = A} σ t e ] b ≡ t [ id ] newest A σ t e a b
  pq : {A : Ty Γ i} {X : Ty (Γ ▷ A) i} {a a' : X ≡ A [ p ]T} → _,_[_] {A = A} p (q a) a' ≡ id
  pq∘ : {A : Ty Γ i} {X : Ty (Γ ▷ A) i} {Y : Ty Δ i} {σ : Sub Δ (Γ ▷ A)} {a : X ≡ A [ p ]T} {b : Y ≡ X [ σ ]T}
    {c : Y ≡ A [ p ∘ σ ]T} → _,_[_] {A = A} (p ∘ σ) (q a [ σ ] b) c ≡ σ
{-# REWRITE q[] pq pq∘ #-}

_↑ : {A : Ty Γ i} (σ : Sub Δ Γ) → Sub (Δ ▷ A [ σ ]T) (Γ ▷ A)
σ ↑ = (σ ∘ p) , q refl [ refl ]

-- The interval
postulate
  _▷I : Con → Con
  pI : Sub (Γ ▷I) Γ
  qI : Int (Γ ▷I)
  _,I_ : Sub Δ Γ → Int Δ → Sub Δ (Γ ▷I)
  start finish : Int Γ

  ,I∘ : {σ : Sub Δ Γ} {r : Int Δ} {δ : Sub Θ Δ} → (σ ,I r) ∘ δ ≡ (σ ∘ δ) ,I (r [ δ ]I)
  pI∘ : {σ : Sub Δ Γ} {r : Int Δ} → pI ∘ (σ ,I r) ≡ σ
  qI[] : {σ : Sub Δ Γ} {r : Int Δ} → qI [ σ ,I r ]I ≡ r
  pqI : _,I_ {Γ = Γ} pI qI ≡ id
  pqI∘ : {σ : Sub Δ (Γ ▷I)} → (pI ∘ σ) ,I (qI [ σ ]I) ≡ σ
  start[] : {σ : Sub Δ Γ} → start [ σ ]I ≡ start
  finish[] : {σ : Sub Δ Γ} → finish [ σ ]I ≡ finish
{-# REWRITE ,I∘ pI∘ qI[] pqI pqI∘ start[] finish[] #-}

_↑I : Sub Δ Γ → Sub (Δ ▷I) (Γ ▷I)
σ ↑I = (σ ∘ pI) ,I qI

-- Functions
postulate
  Π : (A : Ty Γ i) → Ty (Γ ▷ A) i → Ty Γ i
  Π[] : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {σ : Sub Δ Γ} → Π A B [ σ ]T ≡ Π (A [ σ ]T) (B [ σ ↑ ]T)
{-# REWRITE Π[] #-}

⟨_⟩ : Tm Γ A → Sub Γ (Γ ▷ A)
⟨ t ⟩ = id , t [ refl ]

⟨_⟩I : Int Γ → Sub Γ (Γ ▷I)
⟨ r ⟩I = id ,I r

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
