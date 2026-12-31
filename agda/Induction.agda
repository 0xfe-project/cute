module Induction where

open import Equality
open import Syntax
open import Model
open import Model.Sorts
import Model.Substitutions as V
import Model.Contexts as W
import Model.Lifting as L
import Model.Places as R
import Model.Faces as E
import Model.Functions as F
import Model.Pairs as Q
import Model.Sums as O
import Model.Small as Y
import Model.Paths as P
import Model.Numbers as N
import Model.Compositions as C
import Model.Universes as Z

-- Whatever a model says holds for everything in the syntax, and is found by following the syntax.
module Hold (M : Model) where
  open Model.Model M
  open Sorts sorts
  open V.Substitutions substitutions
  open W.Contexts contexts
  open L sorts substitutions contexts
  open R.Places places
  open E.Faces faces
  open F.Functions functions
  open Q.Pairs pairs
  open O.Sums sums
  open Y.Small small
  open P.Paths paths
  open P.PathOperations operations
  open N.Numbers numbers
  open C sorts substitutions contexts places faces numbers
  open C.Compositions compositions
  open Z.Universes universes

  infix 4 _is_
  _is_ : {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} → Tyᴹ Γᴹ i B → Tyᴹ Γᴹ i A → Prop
  _is_ = V._is_ sorts

  postulate
    every-con : (Γ : Con) → Conᴹ Γ
    every-sub : (σ : Sub Δ Γ) → Subᴹ (every-con Δ) (every-con Γ) σ
    every-ty  : (A : Ty Γ i) → Tyᴹ (every-con Γ) i A
    every-tm  : (t : Tm Γ A) → Tmᴹ (every-con Γ) (every-ty A) t
    every-int : (r : Int Γ) → Intᴹ (every-con Γ) r

  equal : {A B : Ty Γ i} → B ≡ A → every-ty B is every-ty A
  equal refl = refl

  same : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {Aᴹ Bᴹ : Tyᴹ Γᴹ i A} → Bᴹ ≡ω Aᴹ → Aᴹ is Bᴹ
  same refl = refl

  equal-tm : {A : Ty Γ i} {s t : Tm Γ A} → s ≡ t → _≡ω_ {A = Σω (Tm Γ A) (Tmᴹ (every-con Γ) (every-ty A))} (s , every-tm s) (t , every-tm t)
  equal-tm refl = refl

  equal-int : {r s : Int Γ} → r ≡ s → _≡ω_ {A = Σω (Int Γ) (Intᴹ (every-con Γ))} (r , every-int r) (s , every-int s)
  equal-int refl = refl

  variable
    σ : Sub Δ Γ
    δ : Sub Θ Δ
    r : Int Γ

  postulate
    every-◇ : every-con ◇ ≡ω₁ ◇ᴹ
    every-▷ : {A : Ty Γ i} → every-con (Γ ▷ A) ≡ω₁ every-con Γ ▷ᴹ every-ty A
    every-▷I : every-con (Γ ▷I) ≡ω₁ every-con Γ ▷Iᴹ
    every-▷F : {r : Int Γ} → every-con (Γ ▷F r) ≡ω₁ every-con Γ ▷Fᴹ every-int r
  {-# REWRITE every-◇ every-▷ every-▷I every-▷F #-}

  postulate
    every-id : every-sub (id {Γ}) ≡ω idᴹ
    every-∘ : every-sub (σ ∘ δ) ≡ω every-sub σ ∘ᴹ every-sub δ
    every-ε : every-sub (ε {Γ}) ≡ω εᴹ
    every-p : {A : Ty Γ i} → every-sub (p {A = A}) ≡ω pᴹ
    every-pI : every-sub (pI {Γ}) ≡ω pIᴹ
    every-start : every-int (start {Γ}) ≡ω startᴹ
    every-finish : every-int (finish {Γ}) ≡ω finishᴹ
    every-qI : every-int (qI {Γ}) ≡ω qIᴹ
    every-[]I : every-int (r [ σ ]I) ≡ω every-int r [ every-sub σ ]Iᴹ
    every-,I : every-sub (σ ,I r) ≡ω every-sub σ ,Iᴹ every-int r
    every-[]T : {A : Ty Γ i} {σ : Sub Δ Γ} → every-ty (A [ σ ]T) ≡ω every-ty A [ every-sub σ ]Tᴹ
    every-opposite : every-int (opposite r) ≡ω oppositeᴹ (every-int r)
    every-∪ : {r s : Int Γ} → every-int (r ∪ s) ≡ω every-int r ∪ᴹ every-int s
    every-∩ : {r s : Int Γ} → every-int (r ∩ s) ≡ω every-int r ∩ᴹ every-int s
    every-pF : {r : Int Γ} → every-sub (pF {r = r}) ≡ω pFᴹ
  {-# REWRITE every-opposite every-∪ every-∩ every-pF #-}
  {-# REWRITE every-id every-∘ every-ε every-p every-pI every-start every-finish every-qI every-[]I every-,I every-[]T #-}

  postulate
    every-,F : {r : Int Γ} {σ : Sub Δ Γ} {e : r [ σ ]I ≡ finish} → every-sub (_,F_ {r = r} σ e) ≡ω every-sub σ ,Fᴹ equal-int e
  {-# REWRITE every-,F #-}

  postulate
    every-[]t : {A : Ty Γ i} {t : Tm Γ A} {B : Ty Δ i} {e : B ≡ A [ σ ]T} →
      every-tm (t [ σ ] e) ≡ω every-tm t [ every-sub σ ]ᴹ equal e
    every-q : {A : Ty Γ i} {X : Ty (Γ ▷ A) i} {e : X ≡ A [ p ]T} → every-tm (q {A = A} e) ≡ω qᴹ (equal e)
    every-, : {A : Ty Γ i} {X : Ty Δ i} {t : Tm Δ X} {e : X ≡ A [ σ ]T} →
      every-sub (_,_[_] {A = A} σ t e) ≡ω every-sub σ ,ᴹ every-tm t [ equal e ]
  {-# REWRITE every-[]t every-q every-, #-}

  postulate
    every-Π : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} → every-ty (Π A B) ≡ω Πᴹ (every-ty A) (every-ty B)
    every-Σ : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} → every-ty (Σ A B) ≡ω Σᴹ (every-ty A) (every-ty B)
    every-Path : {A : Ty (Γ ▷I) i} {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)} →
      every-ty (Path A x y) ≡ω Pathᴹ (every-ty A) (every-tm x) (every-tm y)
    every-Sum : {A B : Ty Γ i} → every-ty (Sum A B) ≡ω Sumᴹ (every-ty A) (every-ty B)
    every-Empty : every-ty (Empty {Γ}) ≡ω Emptyᴹ
    every-Unit : every-ty (Unit {Γ}) ≡ω Unitᴹ
    every-ℕ : every-ty (ℕ {Γ}) ≡ω ℕᴹ
    every-U : every-ty (U {Γ} i) ≡ω Uᴹ i
    every-Up : {A : Ty Γ i} → every-ty (Up A) ≡ω Upᴹ (every-ty A)
  {-# REWRITE every-Π every-Σ every-Sum every-Empty every-Unit every-Path every-ℕ every-U every-Up #-}

  postulate
    every-El : {a : Tm Γ (U i)} → every-ty (El a) ≡ω Elᴹ (every-tm a)
  {-# REWRITE every-El #-}

  postulate
    every-lam : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {C : Ty Γ i} {t : Tm (Γ ▷ A) B} {e : C ≡ Π A B} →
      every-tm (lam {A = A} {B = B} t e) ≡ω lamᴹ (every-tm t) (equal e)
    every-app : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {C D : Ty Γ i} {t : Tm Γ C} {e : C ≡ Π A B} {u : Tm Γ A} {d : D ≡ B [ ⟨ u ⟩ ]T} →
      every-tm (app {A = A} {B = B} t e u d) ≡ω appᴹ (every-tm t) (equal e) (every-tm u) (same [id]Tᴹ) (equal d)
    every-along : {A : Ty (Γ ▷I) i} {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)} {C : Ty Γ i} {t : Tm (Γ ▷I) A}
      {a : t [ ⟨ start ⟩I ] refl ≡ x} {b : t [ ⟨ finish ⟩I ] refl ≡ y} {e : C ≡ Path A x y} →
      every-tm (along {A = A} {x} {y} t a b e) ≡ω alongᴹ (every-tm t) (equal-tm a) (equal-tm b) (equal e)
    every-point : {A : Ty (Γ ▷I) i} {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)} {C D : Ty Γ i} {t : Tm Γ C}
      {e : C ≡ Path A x y} {r : Int Γ} {d : D ≡ A [ ⟨ r ⟩I ]T} →
      every-tm (point {A = A} {x} {y} t e r d) ≡ω pointᴹ (every-tm t) (equal e) (every-int r) (equal d)
    every-ze : {X : Ty Γ zero} {e : X ≡ ℕ} → every-tm (ze e) ≡ω zeᴹ (equal e)
    every-su : {X : Ty Γ zero} {n : Tm Γ ℕ} {e : X ≡ ℕ} → every-tm (su n e) ≡ω suᴹ (every-tm n) (equal e)
    every-code : {A : Ty Γ i} {X : Ty Γ (suc i)} {e : X ≡ U i} → every-tm (code A e) ≡ω codeᴹ (every-ty A) (equal e)
    every-raise : {A : Ty Γ i} {t : Tm Γ A} {X : Ty Γ (suc i)} {e : X ≡ Up A} →
      every-tm (raise {A = A} t e) ≡ω raiseᴹ (every-tm t) (equal e)
    every-lower : {A D : Ty Γ i} {X : Ty Γ (suc i)} {t : Tm Γ X} {e : X ≡ Up A} {d : D ≡ A} →
      every-tm (lower {A = A} t e d) ≡ω lowerᴹ (every-tm t) (equal e) (equal d)
  {-# REWRITE every-lam every-app every-along every-point every-ze every-su every-code every-raise every-lower #-}

  postulate
    every-pair : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {C : Ty Γ i} {t : Tm Γ A} {u : Tm Γ (B [ ⟨ t ⟩ ]T)} {e : C ≡ Σ A B} →
      every-tm (pair {A = A} {B} t u e) ≡ω pairᴹ {Bᴹ = every-ty B} (every-tm t) (same [id]Tᴹ) (every-tm u) (equal e)
    every-part₁ : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {C D : Ty Γ i} {t : Tm Γ C} {e : C ≡ Σ A B} {d : D ≡ A} →
      every-tm (part₁ {A = A} {B} t e d) ≡ω part₁ᴹ {Bᴹ = every-ty B} (every-tm t) (equal e) (equal d)
  {-# REWRITE every-pair every-part₁ #-}
  postulate
    every-part₂ : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {C D : Ty Γ i} {t : Tm Γ C} {e : C ≡ Σ A B} {d : D ≡ B [ ⟨ part₁ {A = A} {B} t e refl ⟩ ]T} →
      every-tm (part₂ {A = A} {B} t e d) ≡ω part₂ᴹ {Bᴹ = every-ty B} (every-tm t) (equal e) (same [id]Tᴹ) (equal d)
  {-# REWRITE every-part₂ #-}

  postulate
    every-inl : {A B C : Ty Γ i} {t : Tm Γ A} {e : C ≡ Sum A B} → every-tm (inl {A = A} {B} t e) ≡ω inlᴹ {Bᴹ = every-ty B} (every-tm t) (equal e)
    every-inr : {A B C : Ty Γ i} {t : Tm Γ B} {e : C ≡ Sum A B} → every-tm (inr {A = A} {B} t e) ≡ω inrᴹ {Aᴹ = every-ty A} (every-tm t) (equal e)
    every-unit : {X : Ty Γ zero} {e : X ≡ Unit} → every-tm (unit e) ≡ω unitᴹ (equal e)
  {-# REWRITE every-inl every-inr every-unit #-}
  postulate
    every-cases : {A B : Ty Γ i} {P : Ty (Γ ▷ Sum A B) j} {l : Tm (Γ ▷ A) (P [ to-inl ]T)} {r : Tm (Γ ▷ B) (P [ to-inr ]T)} {u : Tm Γ (Sum A B)} {D : Ty Γ j} {d : D ≡ P [ ⟨ u ⟩ ]T} →
      every-tm (cases {A = A} {B} P l r u d) ≡ω
        casesᴹ {Aᴹ = every-ty A} {every-ty B} (every-ty P) (same Sum[]ᴹ) (same Sum[]ᴹ) (every-tm l) (every-tm r) (every-tm u) (same [id]Tᴹ) (equal d)
    every-no-case : {P : Ty (Γ ▷ Empty) j} {u : Tm Γ Empty} {D : Ty Γ j} {d : D ≡ P [ ⟨ u ⟩ ]T} → every-tm (no-case P u d) ≡ω no-caseᴹ (every-ty P) (every-tm u) (same Empty[]ᴹ) (equal d)
    every-one-case : {P : Ty (Γ ▷ Unit) j} {t : Tm Γ (P [ ⟨ unit refl ⟩ ]T)} {u : Tm Γ Unit} {D : Ty Γ j} {d : D ≡ P [ ⟨ u ⟩ ]T} →
      every-tm (one-case P t u d) ≡ω one-caseᴹ (every-ty P) (same Unit[]ᴹ) (every-tm t) (every-tm u) (equal d)
  {-# REWRITE every-cases every-no-case every-one-case #-}

  postulate
    every-rec : {P : Ty (Γ ▷ ℕ) i} {z : Tm Γ (P [ ⟨ ze refl ⟩ ]T)} {s : Tm (Γ ▷ ℕ ▷ P) (P [ next ]T)} {n : Tm Γ ℕ}
      {D : Ty Γ i} {d : D ≡ P [ ⟨ n ⟩ ]T} →
      every-tm (rec P z s n d) ≡ω
        recᴹ (every-ty P) (same ℕ[]ᴹ) (same ℕ[]ᴹ) (same ℕ[]ᴹ) (same ℕ[]ᴹ) (every-tm z) (every-tm s) (every-tm n) (equal d)
  {-# REWRITE every-rec #-}

  second-is : (r s : Int Γ) → Second (every-int r) (every-int s)
  second-is r s = equal-int (on-face' r s)
    where
    on-face' : (r s : Int Γ) → s [ pF {r = r} ∘ pF {r = s [ pF {r = r} ]I} ]I ≡ finish
    on-face' r s = on-face

  twice-is : (A : Ty Γ i) (r s : Int Γ) → Twice (every-ty A) (every-int r) (every-int s)
  twice-is A r s = same [∘]Tᴹ

  across-is : (A : Ty Γ i) (r s : Int Γ) → Across (every-ty A) (every-int r) (every-int s) (second-is r s)
  across-is A r s = same (transω [∘]Tᴹ (congω (every-ty A [_]Tᴹ) (pF∘ᴹ (second-is r s))))

  postulate
    every-split : {A C : Ty Γ i} {r s : Int Γ} {h : r ∪ s ≡ finish} {t : Tm (Γ ▷F r) (A [ pF ]T)} {u : Tm (Γ ▷F s) (A [ pF ]T)}
      {a : t [ pF ] refl ≡ u [ second ] refl} {e : C ≡ A} →
      every-tm (split {A = A} {r} {s} h t u a e) ≡ω
        splitᴹ (equal-int h) (every-tm t) (every-tm u) (second-is r s) (twice-is A r s) (across-is A r s) (equal-tm a) (equal e)
    every-absurd : {A : Ty Γ i} {e : start {Γ} ≡ finish} → every-tm (absurd e A) ≡ω absurdᴹ (equal-int e) (every-ty A)
  {-# REWRITE every-split every-absurd #-}

  starts-is : (r : Int Γ) (s : Int (Γ ▷I)) → s ≡ r [ pI ]I → Starts (every-int r) (every-int s)
  starts-is r s c = equal-int (at-start-is r s c)
    where
    at-start-is : (r : Int Γ) (s : Int (Γ ▷I)) → s ≡ r [ pI ]I → s [ pF {r = r} ,I start ]I ≡ finish
    at-start-is r s c = trans (cong (_[ pF ,I start ]I) c) on-face

  postulate
    every-hcomp : {r : Int Γ} {s : Int (Γ ▷I)} {c : s ≡ r [ pI ]I} {u : Tm (Γ ▷I ▷F s) ℕ} {a : Tm Γ ℕ} {b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl}
      {X : Ty Γ zero} {e : X ≡ ℕ} →
      every-tm (hcomp {r = r} {s} c u a b e) ≡ω
        hcompᴹ (equal-int c) (every-tm u) (every-tm a) (starts-is r s c) (same ℕ[]ᴹ) (same ℕ[]ᴹ) (equal-tm b) (equal e)
  {-# REWRITE every-hcomp #-}
