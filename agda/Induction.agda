module Induction where

open import Equality
open import Syntax
open import Syntax.Always
open import Syntax.Kan
open import Terms.Equivalences
open import Terms.EndFaces
open import Terms.Carrying
open import Terms.TypesEqual using (unchanging-nowhere)
open import Terms.Gluing
open import Syntax.Glued
open import Model
open import Model.Sorts
import Model.Substitutions as V
import Model.Contexts as W
import Model.Lifting as L
import Model.Places as R
import Model.Faces as E
import Model.Always as A
import Model.Functions as F
import Model.Pairs as Q
import Model.Sums as O
import Model.Small as Y
import Model.Paths as P
import Model.Numbers as N
import Model.Compositions as C
import Model.Transport as T
import Model.Universes as Z
import Model.Equivalences as H
import Model.Marked as K
import Model.Gluings as G

-- Whatever a model says holds for everything in the syntax, and is found by following the syntax.
module Hold (M : Model) where
  open Model.Model M
  open Sorts sorts
  open V.Substitutions substitutions
  open W.Contexts contexts
  open L sorts substitutions contexts
  open R.Places places
  open E.Faces faces
  open A.Always throughout
  open F.Functions functions
  open Q.Pairs pairs
  open O.Sums sums
  open Y.Small small
  open P.Paths paths
  open P.PathOperations operations
  open N.Numbers numbers
  open T sorts substitutions contexts places faces
  open T.Transport transport
  open C sorts substitutions contexts places faces numbers
  open C.Compositions compositions
  open Z.Universes universes
  open K.MarkedTypes marked
  open H sorts substitutions contexts functions pairs paths
  open G sorts substitutions contexts places faces functions pairs paths numbers transport compositions universes
  open G.GluedTypes glued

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
    every-always : {r : Int (Γ ▷I)} → every-int (always r) ≡ω alwaysᴹ (every-int r)
  {-# REWRITE every-always #-}

  postulate
    every-[]t : {A : Ty Γ i} {t : Tm Γ A} {B : Ty Δ i} {e : B ≡ A [ σ ]T} →
      every-tm (t [ σ ] e) ≡ω every-tm t [ every-sub σ ]ᴹ equal e
    every-q : {A : Ty Γ i} {X : Ty (Γ ▷ A) i} {e : X ≡ A [ p ]T} → every-tm (q {A = A} e) ≡ω qᴹ (equal e)
    every-, : {A : Ty Γ i} {X : Ty Δ i} {t : Tm Δ X} {e : X ≡ A [ σ ]T} →
      every-sub (_,_[_] {A = A} σ t e) ≡ω every-sub σ ,ᴹ every-tm t [ equal e ]
  {-# REWRITE every-[]t every-q every-, #-}

  opaque
    -- A term at a type in the model that is equal to the one its type gives
    over : {A : Ty Γ i} {A'ᴹ : Tyᴹ (every-con Γ) i A} (t : Tm Γ A) → A'ᴹ is every-ty A → Tmᴹ (every-con Γ) A'ᴹ t
    over t e = every-tm t [ idᴹ ]ᴹ transω e (same [id]Tᴹ)

    over-moved : {A : Ty Γ i} {A'ᴹ : Tyᴹ (every-con Γ) i A} (t : Tm Γ A) (e : A'ᴹ is every-ty A) → over t e ≡ω every-tm t [ idᴹ ]ᴹ transω e (same [id]Tᴹ)
    over-moved t e = refl

    over-is : {A : Ty Γ i} (t : Tm Γ A) (e : every-ty A is every-ty A) → over t e ≡ω every-tm t
    over-is t e = [id]tᴹ _

  equal-over : {A : Ty Γ i} {s t : Tm Γ A} → s ≡ t → (e : every-ty A is every-ty A) → _≡ω_ {A = Σω (Tm Γ A) (Tmᴹ (every-con Γ) (every-ty A))} (s , every-tm s) (t , over t e)
  equal-over {t = t} refl e = congω (λ tᴹ → (t , tᴹ)) (symω (over-is t e))

  postulate
    every-Π : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} → every-ty (Π A B) ≡ω Πᴹ (every-ty A) (every-ty B)
    every-Σ : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} → every-ty (Σ A B) ≡ω Σᴹ (every-ty A) (every-ty B)
    every-Path : {A : Ty (Γ ▷I) i} {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)} →
      every-ty (Path A x y) ≡ω Pathᴹ (every-ty A) (over {A'ᴹ = every-ty A [ oneI startᴹ ]Tᴹ} x refl) (over {A'ᴹ = every-ty A [ oneI finishᴹ ]Tᴹ} y refl)
    every-Sum : {A B : Ty Γ i} → every-ty (Sum A B) ≡ω Sumᴹ (every-ty A) (every-ty B)
    every-Empty : every-ty (Empty {Γ}) ≡ω Emptyᴹ
    every-Unit : every-ty (Unit {Γ}) ≡ω Unitᴹ
    every-ℕ : every-ty (ℕ {Γ}) ≡ω ℕᴹ
    every-U : every-ty (U {Γ} i) ≡ω Uᴹ i
    every-Up : {A : Ty Γ i} → every-ty (Up A) ≡ω Upᴹ (every-ty A)
    every-Marked : {n : Nat} {A : Ty Γ i} → every-ty (Marked n A) ≡ω Markedᴹ n (every-ty A)
  {-# REWRITE every-Π every-Σ every-Sum every-Empty every-Unit every-Path every-ℕ every-U every-Up every-Marked #-}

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
      every-tm (along {A = A} {x} {y} t a b e) ≡ω alongᴹ (every-tm t) (equal-over a refl) (equal-over b refl) (equal e)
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
    every-mark : {n : Nat} {A : Ty Γ i} {t : Tm Γ A} {X : Ty Γ i} {e : X ≡ Marked n A} →
      every-tm (mark {A = A} t e) ≡ω markᴹ (every-tm t) (equal e)
    every-unmark : {n : Nat} {A D : Ty Γ i} {X : Ty Γ i} {t : Tm Γ X} {e : X ≡ Marked n A} {d : D ≡ A} →
      every-tm (unmark {A = A} t e d) ≡ω unmarkᴹ (every-tm t) (equal e) (equal d)
  {-# REWRITE every-lam every-app every-along every-point every-ze every-su every-code every-raise every-lower every-mark every-unmark #-}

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

  aside-is : (A : Ty Γ i) (r : Int Γ) (s : Int (Γ ▷I)) (c : s ≡ r [ pI ]I) → Aside (every-ty A) (every-int r) (every-int s) {c} (starts-is r s c)
  aside-is A r s c = same (transω [∘]Tᴹ (congω (every-ty A [_]Tᴹ) (transω assᴹ (transω (congω (pIᴹ ∘ᴹ_) (pF∘ᴹ (starts-is r s c))) pI∘ᴹ))))

  meets-is : {A : Ty Γ i} {r : Int Γ} {s : Int (Γ ▷I)} {c : s ≡ r [ pI ]I} {u : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)} {a : Tm Γ A} (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl) →
    Meets (every-ty A) (every-int r) (every-int s) c (over u refl) (every-tm a) (starts-is r s c) (aside-is A r s c)
  meets-is {A = A} {r} {s} {c} {u} {a} b = transω (equal-tm b) (congω (λ uᴹ → (_ , uᴹ [ sides-startᴹ (every-int r) (every-int s) {c} (starts-is r s c) ]ᴹ aside-is A r s c)) (symω (over-is u refl)))

  postulate
    every-transp : {A : Ty (Γ ▷I) i} {r : Int Γ} {c : Unchanging A r} {t : Tm Γ (A [ ⟨ start ⟩I ]T)} {D : Ty Γ i} {d : D ≡ A [ ⟨ finish ⟩I ]T} →
      every-tm (transp A r c t d) ≡ω transpᴹ (every-ty A) (every-int r) (equal c) (over {A'ᴹ = every-ty A [ oneI startᴹ ]Tᴹ} t refl) (equal d)
    every-comp : {A X : Ty Γ i} {r : Int Γ} {s : Int (Γ ▷I)} {c : s ≡ r [ pI ]I} {u : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)} {a : Tm Γ A} {b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl} {e : X ≡ A} →
      every-tm (comp {A = A} {r} {s} c u a b e) ≡ω
        compᴹ {Aᴹ = every-ty A} {rᴹ = every-int r} {every-int s} (equal-int c) (over {A'ᴹ = every-ty A [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ} u refl) (every-tm a) (starts-is r s c) (aside-is A r s c) (meets-is {A = A} {r} {s} {c} {u} {a} b) (equal e)
  {-# REWRITE every-transp every-comp #-}
  -- Applying a function does not depend on how the type of its results is written.
  same-app : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {A C D : Ty Γ i} {B : Ty (Γ ▷ A) i} {E : Ty Δ i} {t : Tm Δ E} {σ : Sub Γ Δ} {u : Tm Γ A} {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ B'ᴹ : Tyᴹ (Γᴹ ▷ᴹ Aᴹ) i B} {Cᴹ C'ᴹ : Tyᴹ Γᴹ i C} {Dᴹ D'ᴹ : Tyᴹ Γᴹ i D} {Eᴹ : Tyᴹ Δᴹ i E}
    (tᴹ : Tmᴹ Δᴹ Eᴹ t) (σᴹ : Subᴹ Γᴹ Δᴹ σ) {c : Cᴹ is Eᴹ [ σᴹ ]Tᴹ} {c' : C'ᴹ is Eᴹ [ σᴹ ]Tᴹ} {e : Cᴹ is Πᴹ Aᴹ Bᴹ} {e' : C'ᴹ is Πᴹ Aᴹ B'ᴹ}
    (uᴹ : Tmᴹ Γᴹ Aᴹ u) {a a' : Aᴹ is Aᴹ [ idᴹ ]Tᴹ} {d : Dᴹ is Bᴹ [ one uᴹ a ]Tᴹ} {d' : D'ᴹ is B'ᴹ [ one uᴹ a' ]Tᴹ} {f : D'ᴹ is Dᴹ [ idᴹ ]Tᴹ} → Bᴹ ≡ω B'ᴹ → C'ᴹ ≡ω Cᴹ → D'ᴹ ≡ω Dᴹ →
    appᴹ {Aᴹ = Aᴹ} {Bᴹ} (tᴹ [ σᴹ ]ᴹ c) e uᴹ a d [ idᴹ ]ᴹ f ≡ω appᴹ {Aᴹ = Aᴹ} {B'ᴹ} (tᴹ [ σᴹ ]ᴹ c') e' uᴹ a' d'
  same-app tᴹ σᴹ uᴹ refl refl refl = [id]tᴹ _

  -- Nor does replacing variables.
  same-moved : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {A : Ty Γ i} {B : Ty Δ i} {t : Tm Γ A} {σ : Sub Δ Γ} {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ B'ᴹ : Tyᴹ Δᴹ i B} (tᴹ : Tmᴹ Γᴹ Aᴹ t) (σᴹ : Subᴹ Δᴹ Γᴹ σ) {e : Bᴹ is Aᴹ [ σᴹ ]Tᴹ} {e' : B'ᴹ is Aᴹ [ σᴹ ]Tᴹ}
    {f : B'ᴹ is Bᴹ [ idᴹ ]Tᴹ} → B'ᴹ ≡ω Bᴹ → (tᴹ [ σᴹ ]ᴹ e) [ idᴹ ]ᴹ f ≡ω tᴹ [ σᴹ ]ᴹ e'
  same-moved tᴹ σᴹ refl = [id]tᴹ _

  same-last : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ B'ᴹ : Tyᴹ (Γᴹ ▷ᴹ Aᴹ) i B} {e : Bᴹ is Aᴹ [ pᴹ ]Tᴹ} {e' : B'ᴹ is Aᴹ [ pᴹ ]Tᴹ} {f : B'ᴹ is Bᴹ [ idᴹ ]Tᴹ} → B'ᴹ ≡ω Bᴹ →
    qᴹ {Aᴹ = Aᴹ} e [ idᴹ ]ᴹ f ≡ω qᴹ {Aᴹ = Aᴹ} e'
  same-last refl = [id]tᴹ _

  same-end : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {C : Ty Δ i} {σ : Sub Γ Δ} {r : Int Γ} {rᴹ : Intᴹ Γᴹ r} (Cᴹ : Tyᴹ Δᴹ i C) (σᴹ : Subᴹ Γᴹ Δᴹ σ) → Cᴹ [ σᴹ ∘ᴹ pIᴹ ]Tᴹ [ oneI rᴹ ]Tᴹ ≡ω Cᴹ [ σᴹ ]Tᴹ
  same-end Cᴹ σᴹ = transω [∘]Tᴹ (congω (Cᴹ [_]Tᴹ) (transω assᴹ (transω (congω (σᴹ ∘ᴹ_) pI∘ᴹ) idrᴹ)))

  same-end-twice : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {Θᴹ : Conᴹ Θ} {C : Ty Θ i} {σ : Sub Δ Θ} {δ : Sub Γ Δ} {r : Int Γ} {rᴹ : Intᴹ Γᴹ r} (Cᴹ : Tyᴹ Θᴹ i C) (σᴹ : Subᴹ Δᴹ Θᴹ σ) (δᴹ : Subᴹ Γᴹ Δᴹ δ) →
    Cᴹ [ σᴹ ∘ᴹ δᴹ ∘ᴹ pIᴹ ]Tᴹ [ oneI rᴹ ]Tᴹ ≡ω Cᴹ [ σᴹ ∘ᴹ δᴹ ]Tᴹ
  same-end-twice {rᴹ = rᴹ} Cᴹ σᴹ δᴹ = transω (congω (λ νᴹ → Cᴹ [ νᴹ ]Tᴹ [ oneI rᴹ ]Tᴹ) (symω assᴹ)) (same-end Cᴹ (σᴹ ∘ᴹ δᴹ))

  same-ends : {Γᴹ : Conᴹ Γ} {A : Ty (Γ ▷I) i} {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)} (Aᴹ : Tyᴹ (Γᴹ ▷Iᴹ) i A) {xᴹ x'ᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ) x} {yᴹ y'ᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ) y} →
    xᴹ ≡ω x'ᴹ → yᴹ ≡ω y'ᴹ → Pathᴹ Aᴹ xᴹ yᴹ ≡ω Pathᴹ Aᴹ x'ᴹ y'ᴹ
  same-ends Aᴹ refl refl = refl

  -- Types that are built from others
  opaque
    unfolding Fibreᴹ

    every-Fibre : {A B : Ty Γ i} {t : Tm Γ (Arrow A B)} {u : Tm Γ B} → every-ty (Fibre A B t u) ≡ω Fibreᴹ (every-ty A) (every-ty B) (over {A'ᴹ = Arrowᴹ (every-ty A) (every-ty B)} t refl) (every-tm u)
    every-Fibre {A = A} {B} {t} {u} = transω (congω (Σᴹ (every-ty A)) (same-ends (every-ty (B [ p {A = A} ∘ pI ]T))
      (transω (over-moved _ _) (same-app (every-tm t) (pᴹ {Aᴹ = every-ty A}) (every-tm (q {A = A} refl)) (symω [∘]Tᴹ) (congω (Πᴹ (every-ty A [ pᴹ {Aᴹ = every-ty A} ]Tᴹ)) [∘]Tᴹ) (same-end (every-ty B) pᴹ)))
      (transω (over-moved _ _) (same-moved (every-tm u) (pᴹ {Aᴹ = every-ty A}) (same-end (every-ty B) pᴹ)))))
      (congω (λ fᴹ → Fibreᴹ (every-ty A) (every-ty B) fᴹ (every-tm u)) (symω (over-is t refl)))
  {-# REWRITE every-Fibre #-}
  opaque
    unfolding Singleᴹ

    every-Single : {A : Ty Γ i} → every-ty (Single A) ≡ω Singleᴹ (every-ty A)
    every-Single {A = A} = congω (λ xᴹ → Σᴹ (every-ty A) (Πᴹ (every-ty A [ pᴹ ]Tᴹ) xᴹ)) (same-ends (every-ty (A [ p {A = A} ∘ p {A = A [ p ]T} ∘ pI ]T))
      (transω (over-moved _ _) (same-moved (qᴹ {Aᴹ = every-ty A} refl) (pᴹ {Aᴹ = every-ty A [ pᴹ ]Tᴹ}) (same-end-twice (every-ty A) pᴹ pᴹ)))
      (transω (over-moved _ _) (same-last (same-end-twice (every-ty A) pᴹ pᴹ))))
  {-# REWRITE every-Single #-}
  opaque
    unfolding Provenᴹ

    every-Proven : {A B : Ty Γ i} {t : Tm Γ (Arrow A B)} → every-ty (Proven A B t) ≡ω Provenᴹ (every-ty A) (every-ty B) (over {A'ᴹ = Arrowᴹ (every-ty A) (every-ty B)} t refl)
    every-Proven {A = A} {B} {t} = congω (λ fᴹ → Πᴹ (every-ty B) (Singleᴹ (Fibreᴹ (every-ty A [ pᴹ ]Tᴹ) (every-ty B [ pᴹ ]Tᴹ) fᴹ (qᴹ refl))))
      (transω (over-moved _ _) (transω (same-moved (every-tm t) (pᴹ {Aᴹ = every-ty B}) (congω (Πᴹ (every-ty A [ pᴹ {Aᴹ = every-ty B} ]Tᴹ)) [∘]Tᴹ))
        (congω (λ fᴹ → _[_]ᴹ_ {Aᴹ = Arrowᴹ (every-ty A) (every-ty B)} fᴹ (pᴹ {Aᴹ = every-ty B}) (same Arrow[]ᴹ)) (symω (over-is t refl)))))
  {-# REWRITE every-Proven #-}
  proof-is : (A B : Ty Γ i) → every-ty (Proven (A [ p {A = Arrow A B} ]T) (B [ p {A = Arrow A B} ]T) (q refl)) ≡ω
    Provenᴹ {t = q refl} (every-ty A [ pᴹ {Aᴹ = Arrowᴹ (every-ty A) (every-ty B)} ]Tᴹ) (every-ty B [ pᴹ {Aᴹ = Arrowᴹ (every-ty A) (every-ty B)} ]Tᴹ) (qᴹ {Aᴹ = Arrowᴹ (every-ty A) (every-ty B)} (same Arrow[]ᴹ))
  proof-is A B = congω (Provenᴹ (every-ty A [ pᴹ ]Tᴹ) (every-ty B [ pᴹ ]Tᴹ))
      (transω (over-moved _ _) (same-last {Aᴹ = Arrowᴹ (every-ty A) (every-ty B)} (congω (Πᴹ (every-ty A [ pᴹ ]Tᴹ)) [∘]Tᴹ)))

  same-part₁ : {Γᴹ : Conᴹ Γ} {A C D : Ty Γ i} {B : Ty (Γ ▷ A) i} {t : Tm Γ C} {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ B'ᴹ : Tyᴹ (Γᴹ ▷ᴹ Aᴹ) i B} {Cᴹ C'ᴹ : Tyᴹ Γᴹ i C} {Dᴹ : Tyᴹ Γᴹ i D} (tᴹ : Tmᴹ Γᴹ Cᴹ t) {f : C'ᴹ is Cᴹ [ idᴹ ]Tᴹ} {e : Cᴹ is Σᴹ Aᴹ Bᴹ} {e' : C'ᴹ is Σᴹ Aᴹ B'ᴹ} {d : Dᴹ is Aᴹ} →
    Bᴹ ≡ω B'ᴹ → C'ᴹ ≡ω Cᴹ → part₁ᴹ {Aᴹ = Aᴹ} {Bᴹ} tᴹ e d ≡ω part₁ᴹ {Aᴹ = Aᴹ} {B'ᴹ} (tᴹ [ idᴹ ]ᴹ f) e' d
  same-part₁ {Aᴹ = Aᴹ} {Bᴹ} tᴹ {e = e} {d = d} refl refl = congω (λ xᴹ → part₁ᴹ {Aᴹ = Aᴹ} {Bᴹ} xᴹ e d) (symω ([id]tᴹ _))

  opaque
    unfolding Equivalenceᴹ

    every-Equivalence : {A B : Ty Γ i} → every-ty (Equivalence A B) ≡ω Equivalenceᴹ (every-ty A) (every-ty B)
    every-Equivalence {A = A} {B} = congω (Σᴹ (Arrowᴹ (every-ty A) (every-ty B))) (proof-is A B)
  {-# REWRITE every-Equivalence #-}
  opaque
    unfolding Equivalenceᴹ every-Equivalence map-to

    every-map : {A B : Ty Γ i} (e : Tm Γ (Equivalence A B)) → every-tm (map-of {T = A} {B} e) ≡ω map-ofᴹ {Tᴹ = every-ty A} {every-ty B} (over {A'ᴹ = Equivalenceᴹ (every-ty A) (every-ty B)} e refl)
    every-map {A = A} {B} e = transω (same-part₁ {Aᴹ = Arrowᴹ (every-ty A) (every-ty B)} (every-tm e) (proof-is A B)
      (congω (Σᴹ (Arrowᴹ (every-ty A) (every-ty B))) (symω (proof-is A B)))) (congω (λ eᴹ → map-ofᴹ {Tᴹ = every-ty A} {every-ty B} eᴹ) (symω (over-moved e _)))
  up-into : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {Θᴹ : Conᴹ Θ} {σ : Sub Δ Γ} {δ : Sub Θ Δ} {r : Int Θ} (σᴹ : Subᴹ Δᴹ Γᴹ σ) (δᴹ : Subᴹ Θᴹ Δᴹ δ) (rᴹ : Intᴹ Θᴹ r) → upI σᴹ ∘ᴹ (δᴹ ,Iᴹ rᴹ) ≡ω (σᴹ ∘ᴹ δᴹ) ,Iᴹ rᴹ
  up-into σᴹ δᴹ rᴹ = transω ,I∘ᴹ (transω (congω (λ νᴹ → νᴹ ,Iᴹ (qIᴹ [ δᴹ ,Iᴹ rᴹ ]Iᴹ)) (transω assᴹ (congω (σᴹ ∘ᴹ_) pI∘ᴹ))) (congω ((σᴹ ∘ᴹ δᴹ) ,Iᴹ_) qI[]ᴹ))

  up-type : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {Θᴹ : Conᴹ Θ} {L : Ty (Γ ▷I) i} {σ : Sub Δ Γ} {δ : Sub Θ Δ} {r : Int Θ} (Lᴹ : Tyᴹ (Γᴹ ▷Iᴹ) i L) (σᴹ : Subᴹ Δᴹ Γᴹ σ) (δᴹ : Subᴹ Θᴹ Δᴹ δ) (rᴹ : Intᴹ Θᴹ r) →
    Lᴹ [ upI σᴹ ]Tᴹ [ δᴹ ,Iᴹ rᴹ ]Tᴹ ≡ω Lᴹ [ (σᴹ ∘ᴹ δᴹ) ,Iᴹ rᴹ ]Tᴹ
  up-type Lᴹ σᴹ δᴹ rᴹ = transω [∘]Tᴹ (congω (Lᴹ [_]Tᴹ) (up-into σᴹ δᴹ rᴹ))

  nowhere-is : (L : Ty (Γ ▷I) i) → NowhereChanging (every-ty L)
  nowhere-is L = transω (same (symω (up-type (every-ty L) pᴹ (pFᴹ ∘ᴹ pIᴹ) qIᴹ)))
    (transω (equal (unchanging-nowhere {A = L [ p {A = L [ ⟨ start ⟩I ]T} ↑I ]T})) (same (up-type (every-ty L) pᴹ (pFᴹ ∘ᴹ pIᴹ) startᴹ)))
  under-is : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {A B : Ty Γ i} {σ : Sub Δ Γ} {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ Γᴹ i B} (σᴹ : Subᴹ Δᴹ Γᴹ σ) → Bᴹ is Aᴹ → Bᴹ [ σᴹ ]Tᴹ is Aᴹ [ σᴹ ]Tᴹ
  under-is σᴹ refl = refl

  end-moved : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {L : Ty (Γ ▷I) i} {σ : Sub Δ Γ} {r : Int Γ} (Lᴹ : Tyᴹ (Γᴹ ▷Iᴹ) i L) (σᴹ : Subᴹ Δᴹ Γᴹ σ) (rᴹ : Intᴹ Γᴹ r) → Lᴹ [ upI σᴹ ]Tᴹ [ oneI (rᴹ [ σᴹ ]Iᴹ) ]Tᴹ ≡ω Lᴹ [ oneI rᴹ ]Tᴹ [ σᴹ ]Tᴹ
  end-moved Lᴹ σᴹ rᴹ = transω (up-type Lᴹ σᴹ idᴹ (rᴹ [ σᴹ ]Iᴹ))
    (symω (transω [∘]Tᴹ (congω (Lᴹ [_]Tᴹ) (transω ,I∘ᴹ (congω (_,Iᴹ (rᴹ [ σᴹ ]Iᴹ)) (transω idlᴹ (symω idrᴹ)))))))

  goes-is : (L : Ty (Γ ▷I) i) {B : Ty Γ i} → B ≡ L [ ⟨ finish ⟩I ]T → Goes (every-ty L) (every-ty B)
  goes-is L b = transω (under-is pᴹ (equal b)) (same (transω (congω (λ rᴹ → every-ty L [ upI pᴹ ]Tᴹ [ oneI rᴹ ]Tᴹ) (symω finish[]ᴹ)) (end-moved (every-ty L) pᴹ finishᴹ)))

  comes-is : (L : Ty (Γ ▷I) i) → Comes (every-ty L)
  comes-is L = same (symω (transω (congω (λ rᴹ → every-ty L [ upI pᴹ ]Tᴹ [ oneI rᴹ ]Tᴹ) (symω start[]ᴹ)) (end-moved (every-ty L) pᴹ startᴹ)))
  opaque
    unfolding along-map along-mapᴹ

    every-along-map : (L : Ty (Γ ▷I) i) {B D : Ty Γ i} (b : B ≡ L [ ⟨ finish ⟩I ]T) (d : D ≡ Arrow (L [ ⟨ start ⟩I ]T) B) {dᴹ : every-ty D is Arrowᴹ (every-ty L [ oneI startᴹ ]Tᴹ) (every-ty B)} →
      every-tm (along-map L b d) ≡ω along-mapᴹ (every-ty L) (every-ty B) (nowhere-is L) (goes-is L b) (comes-is L) (equal b) dᴹ
    every-along-map L {B} b d {dᴹ} = congω (λ tᴹ → lamᴹ {Aᴹ = every-ty L [ oneI startᴹ ]Tᴹ} {every-ty B [ pᴹ ]Tᴹ} (transpᴹ (every-ty L [ upI pᴹ ]Tᴹ) startᴹ (nowhere-is L) tᴹ (goes-is L b)) dᴹ)
      (transω (over-moved _ _) (same-last (transω (up-type (every-ty L) pᴹ idᴹ startᴹ) (congω (λ σᴹ → every-ty L [ σᴹ ,Iᴹ startᴹ ]Tᴹ) idrᴹ))))
  opaque
    unfolding turned turnedᴹ

    every-turned : {r : Int Γ} → every-int (turned r) ≡ω turnedᴹ (every-int r)
    every-turned = refl
  {-# REWRITE every-turned #-}

  -- The same with types in the model that are equal to the ones the types give
  map-over : {A B : Ty Γ i} {Bᴹ : Tyᴹ (every-con Γ) i B} (e : Tm Γ (Equivalence A B)) → Bᴹ ≡ω every-ty B → {a : Arrowᴹ (every-ty A) Bᴹ is every-ty (Arrow A B)} {b : Equivalenceᴹ (every-ty A) Bᴹ is every-ty (Equivalence A B)} →
    over {A'ᴹ = Arrowᴹ (every-ty A) Bᴹ} (map-of {T = A} {B} e) a ≡ω map-ofᴹ {Tᴹ = every-ty A} {Bᴹ} (over {A'ᴹ = Equivalenceᴹ (every-ty A) Bᴹ} e b)
  map-over {A = A} {B} e refl {a} = transω (over-is (map-of {T = A} {B} e) a) (every-map {A = A} {B} e)
  along-over : (L : Ty (Γ ▷I) i) {B D : Ty Γ i} (b : B ≡ L [ ⟨ finish ⟩I ]T) (d : D ≡ Arrow (L [ ⟨ start ⟩I ]T) B) {Lᴹ : Tyᴹ (every-con Γ ▷Iᴹ) i L} {Bᴹ : Tyᴹ (every-con Γ) i B} {Dᴹ : Tyᴹ (every-con Γ) i D} →
    Lᴹ ≡ω every-ty L → Bᴹ ≡ω every-ty B → Dᴹ ≡ω every-ty D → {a : Dᴹ is every-ty D} {v : NowhereChanging Lᴹ} {g : Goes Lᴹ Bᴹ} {h : Comes Lᴹ} {b' : Bᴹ is Lᴹ [ oneI finishᴹ ]Tᴹ} {d' : Dᴹ is Arrowᴹ (Lᴹ [ oneI startᴹ ]Tᴹ) Bᴹ} →
    over {A'ᴹ = Dᴹ} (along-map L b d) a ≡ω along-mapᴹ Lᴹ Bᴹ v g h b' d'
  along-over L b d refl refl refl {a} = transω (over-is (along-map L b d) a) (every-along-map L b d)
  every-source : (x : Source Γ i) → Sourceᴹ (every-con Γ) x
  every-source (given r A B e) = givenᴹ (every-int r) (every-ty A) (every-ty B) (over {A'ᴹ = Equivalenceᴹ (every-ty A) (every-ty B [ pFᴹ {rᴹ = every-int r} ]Tᴹ)} e refl)
  every-source (composed r {s} c A B b) = composedᴹ (every-int r) (every-int s) (equal-int c) (every-ty A) (every-ty B) (starts-is r s c) (equal b)
  gives-moved : {Γᴹ : Conᴹ Γ} {x : Source Γ i} {xᴹ : Sourceᴹ Γᴹ x} {r : Int Γ} {A : Ty (Γ ▷F r) i} {B : Ty Γ i} {m : Tm (Γ ▷F r) (Arrow A (B [ pF ]T))} {rᴹ : Intᴹ Γᴹ r} {Aᴹ : Tyᴹ (Γᴹ ▷Fᴹ rᴹ) i A} {Bᴹ : Tyᴹ Γᴹ i B}
    {mᴹ nᴹ : Tmᴹ (Γᴹ ▷Fᴹ rᴹ) (Arrowᴹ Aᴹ (Bᴹ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ)) m} → nᴹ ≡ω mᴹ → Givesᴹ xᴹ rᴹ Aᴹ Bᴹ mᴹ → Givesᴹ xᴹ rᴹ Aᴹ Bᴹ nᴹ
  gives-moved refl g = g

  arrow-is : {r : Int Γ} (A : Ty (Γ ▷F r) i) (B : Ty Γ i) → Arrowᴹ (every-ty A) (every-ty B [ pFᴹ {rᴹ = every-int r} ]Tᴹ) is every-ty (Arrow A (B [ pF {r = r} ]T))
  arrow-is A B = same (congω (Πᴹ (every-ty A)) (symω [∘]Tᴹ))
  every-gives : {x : Source Γ i} {r : Int Γ} {A : Ty (Γ ▷F r) i} {B : Ty Γ i} {m : Tm (Γ ▷F r) (Arrow A (B [ pF ]T))} → Gives x r A B m →
    Givesᴹ (every-source x) (every-int r) (every-ty A) (every-ty B) (over {A'ᴹ = Arrowᴹ (every-ty A) (every-ty B [ pFᴹ {rᴹ = every-int r} ]Tᴹ)} m (arrow-is A B))
  every-gives (gives-given {r = r} {A} {B} {e}) = gives-moved (map-over {A = A} {B [ pF {r = r} ]T} e refl) gives-givenᴹ
  every-gives (gives-composed {r = r} {s} {c} {A} {B} {b}) =
    gives-moved (along-over L b refl refl refl (congω (Πᴹ (every-ty (A [ sides-end {r = r} {s} c ]T))) [∘]Tᴹ))
      (gives-composedᴹ (equal-int (ends-is c)) (equal-int (backs-is c)) (nowhere-is L) (goes-is L {B [ pF {r = r} ]T} b) (comes-is L) (finish-is L {B [ pF {r = r} ]T} b) (same-arrow (start-is L)))
    where
    L = A [ sides-back {r = r} {s} c ]T
    ends-is : {Γ : Con} {r : Int Γ} {s : Int (Γ ▷I)} → s ≡ r [ pI ]I → s [ pF {r = r} ,I finish ]I ≡ finish
    ends-is c = trans (cong (_[ pF ,I finish ]I) c) on-face
    backs-is : {Γ : Con} {r : Int Γ} {s : Int (Γ ▷I)} → s ≡ r [ pI ]I → s [ (pF {r = r} ∘ pI) ,I turned qI ]I ≡ finish
    backs-is c = trans (cong (_[ (pF ∘ pI) ,I turned qI ]I) c) (cong (_[ pI ]I) on-face)
    finish-is : {Γ : Con} (L : Ty (Γ ▷I) i) {B : Ty Γ i} → B ≡ L [ ⟨ finish ⟩I ]T → every-ty B is every-ty L [ oneI finishᴹ ]Tᴹ
    finish-is L b = equal b
    start-is : {Γ : Con} (L : Ty (Γ ▷I) i) → every-ty (L [ ⟨ start ⟩I ]T) is every-ty L [ oneI startᴹ ]Tᴹ
    start-is L = equal refl
    same-arrow : {Γ : Con} {Γᴹ : Conᴹ Γ} {A A' B : Ty Γ i} {Aᴹ : Tyᴹ Γᴹ i A} {A'ᴹ : Tyᴹ Γᴹ i A'} {Bᴹ : Tyᴹ Γᴹ i B} → A'ᴹ is Aᴹ → Arrowᴹ A'ᴹ Bᴹ is Arrowᴹ Aᴹ Bᴹ
    same-arrow refl = refl
  every-gluing : (g : Gluing Γ i) → Gluingᴹ (every-con Γ) g
  every-gluing g = gluingᴹ (every-source (source g)) (every-int (face g)) (every-ty (on g)) (every-ty (under g))
    (over {A'ᴹ = Arrowᴹ (every-ty (on g)) (every-ty (under g) [ pFᴹ {rᴹ = every-int (face g)} ]Tᴹ)} (map g) (arrow-is (on g) (under g))) (every-gives (gives g))

  call-over : {A B : Ty Γ i} {Bᴹ : Tyᴹ (every-con Γ) i B} (f : Tm Γ (Arrow A B)) (t : Tm Γ A) → Bᴹ ≡ω every-ty B → {a : Arrowᴹ (every-ty A) Bᴹ is every-ty (Arrow A B)} {d : Bᴹ ≡ω every-ty B} →
    callᴹ {Tᴹ = every-ty A} {Bᴹ} (over {A'ᴹ = Arrowᴹ (every-ty A) Bᴹ} f a) (every-tm t) d ≡ω every-tm (call {T = A} {B} f t)
  call-over {A = A} {B} f t refl {a} {d} = congω (λ fᴹ → callᴹ {Tᴹ = every-ty A} {every-ty B} fᴹ (every-tm t) d) (over-is f a)
  same-term : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {Aᴹ : Tyᴹ Γᴹ i A} {t : Tm Γ A} {tᴹ uᴹ : Tmᴹ Γᴹ Aᴹ t} → tᴹ ≡ω uᴹ → Same Aᴹ tᴹ uᴹ
  same-term refl = refl

  fits-is : (g : Gluing Γ i) {t : Tm (Γ ▷F face g) (on g)} {b : Tm Γ (under g)} → Fits g t b → Fitsᴹ (every-gluing g) (every-tm t) (every-tm b)
  fits-is g {t} {b} h = transω (same-term (call-over {B = under g [ pF {r = face g} ]T} (map g) t refl {arrow-is (on g) (under g)} {refl})) (equal-tm h)
  postulate
    every-Glued : {g : Gluing Γ i} → every-ty (Glued g) ≡ω Gluedᴹ (every-gluing g)
  {-# REWRITE every-Glued #-}

  postulate
    every-unglue : {g : Gluing Γ i} {X D : Ty Γ i} {t : Tm Γ X} {e : X ≡ Glued g} {d : D ≡ under g} →
      every-tm (unglue {g = g} t e d) ≡ω unglueᴹ (every-gluing g) (every-tm t) (equal e) (equal d)
    every-glue : {g : Gluing Γ i} {X : Ty Γ i} {t : Tm (Γ ▷F face g) (on g)} {b : Tm Γ (under g)} {h : Fits g t b} {e : X ≡ Glued g} →
      every-tm (glue {g = g} t b h e) ≡ω glueᴹ (every-gluing g) (every-tm t) (every-tm b) (fits-is g h) (equal e)
  {-# REWRITE every-unglue every-glue #-}
