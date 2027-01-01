module Fragment.Contexts where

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

⟨_⟩ : Tm Γ A → Sub Γ (Γ ▷ A)
⟨ t ⟩ = id , t [ refl ]

⟨_⟩I : Int Γ → Sub Γ (Γ ▷I)
⟨ r ⟩I = id ,I r
