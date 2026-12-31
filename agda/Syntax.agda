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

-- Places have the operations of the interval. A face is where a place is at the finish.
infixl 6 _∪_
infixl 7 _∩_
postulate
  opposite : Int Γ → Int Γ
  _∪_ _∩_ : Int Γ → Int Γ → Int Γ

private variable
  r s : Int Γ

postulate
  opposite[] : {r : Int Γ} {σ : Sub Δ Γ} → opposite r [ σ ]I ≡ opposite (r [ σ ]I)
  ∪[] : {r s : Int Γ} {σ : Sub Δ Γ} → (r ∪ s) [ σ ]I ≡ r [ σ ]I ∪ s [ σ ]I
  ∩[] : {r s : Int Γ} {σ : Sub Δ Γ} → (r ∩ s) [ σ ]I ≡ r [ σ ]I ∩ s [ σ ]I
  opposite-start : opposite (start {Γ}) ≡ finish
  opposite-finish : opposite (finish {Γ}) ≡ start
  opposite-opposite : opposite (opposite r) ≡ r
  opposite-∪ : opposite (r ∪ s) ≡ opposite r ∩ opposite s
  opposite-∩ : opposite (r ∩ s) ≡ opposite r ∪ opposite s
  start-∪ : start ∪ r ≡ r
  ∪-start : r ∪ start ≡ r
  finish-∪ : finish ∪ r ≡ finish
  ∪-finish : r ∪ finish ≡ finish
  start-∩ : start ∩ r ≡ start
  ∩-start : r ∩ start ≡ start
  finish-∩ : finish ∩ r ≡ r
  ∩-finish : r ∩ finish ≡ r
{-# REWRITE opposite[] ∪[] ∩[] opposite-start opposite-finish opposite-opposite opposite-∪ opposite-∩ #-}
{-# REWRITE start-∪ ∪-start finish-∪ ∪-finish start-∩ ∩-start finish-∩ ∩-finish #-}
postulate
  ∪-swap : (r s : Int Γ) → r ∪ s ≡ s ∪ r
  ∪-regroup : (r s t : Int Γ) → (r ∪ s) ∪ t ≡ r ∪ (s ∪ t)
  ∪-absorbs : (r s : Int Γ) → r ∪ (r ∩ s) ≡ r
  ∩-over-∪ : (r s t : Int Γ) → r ∩ (s ∪ t) ≡ (r ∩ s) ∪ (r ∩ t)

-- What is given in Γ ▷F r is given only where r is at the finish.
infixl 5 _▷F_ _,F_
postulate
  _▷F_ : (Γ : Con) → Int Γ → Con
  pF : Sub (Γ ▷F r) Γ
  on-face : {r : Int Γ} → r [ pF {r = r} ]I ≡ finish
  _,F_ : {r : Int Γ} (σ : Sub Δ Γ) → r [ σ ]I ≡ finish → Sub Δ (Γ ▷F r)

  ,F∘ : {r : Int Γ} {σ : Sub Δ Γ} {e : r [ σ ]I ≡ finish} {δ : Sub Θ Δ} → _,F_ {r = r} σ e ∘ δ ≡ (σ ∘ δ) ,F cong (_[ δ ]I) e
  pF∘ : {r : Int Γ} {σ : Sub Δ Γ} {e : r [ σ ]I ≡ finish} → pF ∘ (_,F_ {r = r} σ e) ≡ σ
  pqF : {r : Int Γ} {e : r [ pF {r = r} ]I ≡ finish} → _,F_ {r = r} pF e ≡ id
  pqF∘ : {r : Int Γ} {σ : Sub Δ (Γ ▷F r)} {e : r [ pF ∘ σ ]I ≡ finish} → _,F_ {r = r} (pF ∘ σ) e ≡ σ
{-# REWRITE ,F∘ pF∘ pqF pqF∘ #-}

_↑F : {r : Int Γ} (σ : Sub Δ Γ) → Sub (Δ ▷F r [ σ ]I) (Γ ▷F r)
σ ↑F = (σ ∘ pF) ,F on-face

-- Where both places are at the finish
second : {r s : Int Γ} → Sub (Γ ▷F r ▷F s [ pF ]I) (Γ ▷F s)
second = (pF ∘ pF) ,F on-face

-- A term can be given on two faces that cover everything, if it is the same where they meet.
postulate
  split : {A : Ty Γ i} {r s : Int Γ} → r ∪ s ≡ finish → (t : Tm (Γ ▷F r) (A [ pF ]T)) (u : Tm (Γ ▷F s) (A [ pF ]T)) →
    t [ pF ] refl ≡ u [ second ] refl → C ≡ A → Tm Γ C
  split[] : {A C : Ty Γ i} {r s : Int Γ} {h : r ∪ s ≡ finish} {t : Tm (Γ ▷F r) (A [ pF ]T)} {u : Tm (Γ ▷F s) (A [ pF ]T)}
    {a : t [ pF ] refl ≡ u [ second ] refl} {e : C ≡ A} {σ : Sub Δ Γ} {X : Ty Δ i} {e' : X ≡ C [ σ ]T} →
    split {A = A} {r} {s} h t u a e [ σ ] e' ≡
      split {A = A [ σ ]T} {r [ σ ]I} {s [ σ ]I} (cong (_[ σ ]I) h) (t [ σ ↑F ] refl) (u [ σ ↑F ] refl)
        (cong (λ v → v [ σ ↑F ↑F ] refl) a) (trans e' (cong (_[ σ ]T) e))
{-# REWRITE split[] #-}
postulate
  split-first : {A C : Ty Γ i} {r s : Int Γ} {h : r ∪ s ≡ finish} {t : Tm (Γ ▷F r) (A [ pF ]T)} {u : Tm (Γ ▷F s) (A [ pF ]T)}
    {a : t [ pF ] refl ≡ u [ second ] refl} {e : C ≡ A} (f : r ≡ finish) → split {A = A} h t u a e ≡ t [ id ,F f ] e
  split-second : {A C : Ty Γ i} {r s : Int Γ} {h : r ∪ s ≡ finish} {t : Tm (Γ ▷F r) (A [ pF ]T)} {u : Tm (Γ ▷F s) (A [ pF ]T)}
    {a : t [ pF ] refl ≡ u [ second ] refl} {e : C ≡ A} (f : s ≡ finish) → split {A = A} h t u a e ≡ u [ id ,F f ] e
  split-same : {A : Ty Γ i} {r s : Int Γ} (h : r ∪ s ≡ finish) (t : Tm Γ A) → split {A = A} {r} {s} h (t [ pF ] refl) (t [ pF ] refl) refl refl ≡ t

-- A split term computes once one of its faces is reached.
split-finish-first : {A C : Ty Γ i} {s : Int Γ} {h : finish ∪ s ≡ finish} {t : Tm (Γ ▷F finish) (A [ pF ]T)} {u : Tm (Γ ▷F s) (A [ pF ]T)}
  {a : t [ pF ] refl ≡ u [ second ] refl} {e : C ≡ A} → split {A = A} {finish} {s} h t u a e ≡ t [ id ,F refl ] e
split-finish-first = split-first refl

split-finish-second : {A C : Ty Γ i} {r : Int Γ} {h : r ∪ finish ≡ finish} {t : Tm (Γ ▷F r) (A [ pF ]T)} {u : Tm (Γ ▷F finish) (A [ pF ]T)}
  {a : t [ pF ] refl ≡ u [ second ] refl} {e : C ≡ A} → split {A = A} {r} {finish} h t u a e ≡ u [ id ,F refl ] e
split-finish-second = split-second refl
{-# REWRITE split-finish-first split-finish-second #-}

-- Nothing has to be given where the start is the finish.
postulate
  absurd : start {Γ} ≡ finish → (A : Ty Γ i) → Tm Γ A
  absurd-any : {A : Ty Γ i} (e : start {Γ} ≡ finish) (t : Tm Γ A) → absurd e A ≡ t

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

-- Compositions of numbers. The sides are lines of numbers that are given on a face r and start at the base.
-- The face s is r on the line. The result is where the sides finish, wherever the face is reached.
sides-start : {r : Int Γ} {s : Int (Γ ▷I)} → s ≡ r [ pI ]I → Sub (Γ ▷F r) (Γ ▷I ▷F s)
sides-start c = (pF ,I start) ,F trans (cong (_[ pF ,I start ]I) c) on-face

sides-finish : {r : Int Γ} {s : Int (Γ ▷I)} → s ≡ r [ pI ]I → r ≡ finish → Sub Γ (Γ ▷I ▷F s)
sides-finish c f = ⟨ finish ⟩I ,F trans (cong (_[ ⟨ finish ⟩I ]I) c) f

number-before : Tm Γ ℕ → Tm Γ ℕ
number-before n = rec ℕ (ze refl) (q refl [ p ] refl) n refl

su-same : {m n : Tm Γ ℕ} → su m refl ≡ su n refl → m ≡ n
su-same = cong number-before

postulate
  hcomp : {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Γ ▷I ▷F s) ℕ) (a : Tm Γ ℕ) →
    a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl → X ≡ ℕ → Tm Γ X
  hcomp[] : {r : Int Γ} {s : Int (Γ ▷I)} {c : s ≡ r [ pI ]I} {u : Tm (Γ ▷I ▷F s) ℕ} {a : Tm Γ ℕ} {b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl}
    {X : Ty Γ zero} {Y : Ty Δ zero} {e : X ≡ ℕ} {σ : Sub Δ Γ} {e' : Y ≡ X [ σ ]T} →
    hcomp {r = r} {s} c u a b e [ σ ] e' ≡
      hcomp {r = r [ σ ]I} {s [ σ ↑I ]I} (cong (_[ σ ↑I ]I) c) (u [ σ ↑I ↑F ] refl) (a [ σ ] refl) (cong (λ v → v [ σ ↑F ] refl) b)
        (trans e' (cong (_[ σ ]T) e))
{-# REWRITE hcomp[] #-}
postulate
  hcomp-ze : {r : Int Γ} {s : Int (Γ ▷I)} {c : s ≡ r [ pI ]I} {x : ℕ ≡ ℕ} {y : ℕ ≡ ℕ} {b : ze {X = ℕ {Γ ▷F r}} refl ≡ ze refl} {X : Ty Γ zero} {e : X ≡ ℕ} →
    hcomp {r = r} {s} c (ze x) (ze y) b e ≡ ze e
  hcomp-su : {r : Int Γ} {s : Int (Γ ▷I)} {c : s ≡ r [ pI ]I} {u : Tm (Γ ▷I ▷F s) ℕ} {a : Tm Γ ℕ} {x : ℕ ≡ ℕ} {y : ℕ ≡ ℕ}
    {b : su (a [ pF {r = r} ] refl) refl ≡ su (u [ sides-start c ] refl) refl} {X : Ty Γ zero} {e : X ≡ ℕ} →
    hcomp {r = r} {s} c (su u x) (su a y) b e ≡ su (hcomp {r = r} {s} c u a (su-same b) refl) e
  hcomp-reached : {r : Int Γ} {s : Int (Γ ▷I)} {c : s ≡ r [ pI ]I} {u : Tm (Γ ▷I ▷F s) ℕ} {a : Tm Γ ℕ} {b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl}
    {X : Ty Γ zero} {e : X ≡ ℕ} (f : r ≡ finish) → hcomp {r = r} {s} c u a b e ≡ u [ sides-finish c f ] e

hcomp-finish : {s : Int (Γ ▷I)} {c : s ≡ finish} {u : Tm (Γ ▷I ▷F s) ℕ} {a : Tm Γ ℕ} {b : a [ pF {r = finish} ] refl ≡ u [ sides-start c ] refl}
  {X : Ty Γ zero} {e : X ≡ ℕ} → hcomp {r = finish} {s} c u a b e ≡ u [ sides-finish c refl ] e
hcomp-finish = hcomp-reached refl
{-# REWRITE hcomp-ze hcomp-su hcomp-finish #-}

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
