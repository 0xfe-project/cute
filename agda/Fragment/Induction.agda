module Fragment.Induction where

open import Equality
open import Fragment.Contexts
open import Fragment.Places
open import Fragment.Functions
open import Fragment.Pairs
open import Fragment.Paths
open import Fragment.Universes
open import Fragment.Model.Sorts
import Fragment.Model.Substitutions as V
import Fragment.Model.Contexts as W
import Fragment.Model.Lifting as L
import Fragment.Model.Places as R
import Fragment.Model.Functions as F
import Fragment.Model.Pairs as Q
import Fragment.Model.Paths as P
import Fragment.Model.Universes as Z

record Model : Setω₂ where
  field
    sorts : Sorts
    substitutions : V.Substitutions sorts
    contexts : W.Contexts sorts substitutions
    places : R.Places sorts substitutions contexts
    functions : F.Functions sorts substitutions contexts
    pairs : Q.Pairs sorts substitutions contexts
    paths : P.Paths sorts substitutions contexts
    universes : Z.Universes sorts substitutions contexts

-- Whatever a model says holds for everything in the language, and is found by following it.
module Hold (M : Model) where
  open Model M
  open Sorts sorts
  open V.Substitutions substitutions
  open W.Contexts contexts
  open L sorts substitutions contexts
  open R.Places places
  open F.Functions functions
  open Q.Pairs pairs
  open P.Paths paths
  open P.PathOperations operations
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
  {-# REWRITE every-◇ every-▷ every-▷I #-}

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
  {-# REWRITE every-opposite every-∪ every-∩ #-}
  {-# REWRITE every-id every-∘ every-ε every-p every-pI every-start every-finish every-qI every-[]I every-,I every-[]T #-}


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
    every-U : every-ty (U {Γ} i) ≡ω Uᴹ i
    every-Up : {A : Ty Γ i} → every-ty (Up A) ≡ω Upᴹ (every-ty A)
  {-# REWRITE every-Π every-Σ every-Path every-U every-Up #-}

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
    every-code : {A : Ty Γ i} {X : Ty Γ (suc i)} {e : X ≡ U i} → every-tm (code A e) ≡ω codeᴹ (every-ty A) (equal e)
    every-raise : {A : Ty Γ i} {t : Tm Γ A} {X : Ty Γ (suc i)} {e : X ≡ Up A} →
      every-tm (raise {A = A} t e) ≡ω raiseᴹ (every-tm t) (equal e)
    every-lower : {A D : Ty Γ i} {X : Ty Γ (suc i)} {t : Tm Γ X} {e : X ≡ Up A} {d : D ≡ A} →
      every-tm (lower {A = A} t e d) ≡ω lowerᴹ (every-tm t) (equal e) (equal d)
  {-# REWRITE every-lam every-app every-along every-point every-code every-raise every-lower #-}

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
