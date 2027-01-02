module Joined where

open import Equality
open import Syntax
open import Terms.EndFaces

-- Some terms can be rewritten in two ways. The two results are equal in every case, so no equation is added by accident.

p∘-q[] : {A : Ty Γ i} {X Y : Ty Δ i} {σ : Sub Δ Γ} {t : Tm Δ X} (e : X ≡ A [ σ ]T) (a : Y ≡ X) (c : Y ≡ A [ σ ]T) →
  _,_[_] {A = A} σ (t [ id ] a) c ≡ σ , t [ e ]
p∘-q[] refl refl c = refl

q[]-pq : {A : Ty Γ i} {X Y Z : Ty (Γ ▷ A) i} (a : X ≡ A [ p ]T) (a' : Z ≡ A [ p ]T) (b : Y ≡ X) (b' : Y ≡ Z) →
  q a' [ id ] b' ≡ q a [ id ] b
q[]-pq refl refl refl b' = refl

q[]-pq∘ : {A : Ty Γ i} {X Z : Ty (Γ ▷ A) i} {Y W : Ty Δ i} {σ : Sub Δ (Γ ▷ A)} (a : X ≡ A [ p ]T) (a' : Z ≡ A [ p ]T)
  (b : Y ≡ X [ σ ]T) (b' : W ≡ Z [ σ ]T) (c : Y ≡ W) → (q a' [ σ ] b') [ id ] c ≡ q a [ σ ] b
q[]-pq∘ refl refl refl refl c = refl

pq∘-idr : {A : Ty Γ i} {X Y : Ty (Γ ▷ A) i} (a : X ≡ A [ p ]T) (b : Y ≡ X) (c : Y ≡ A [ p ]T) →
  _,_[_] {A = A} p (q a [ id ] b) c ≡ id
pq∘-idr refl refl c = refl

start-Pathβ : {A : Ty (Γ ▷I) i} {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {t : Tm (Γ ▷I) A} {D : Ty Γ i} (a : t [ ⟨ start ⟩I ] refl ≡ x)
  (d : D ≡ A [ ⟨ start ⟩I ]T) → x [ id ] d ≡ t [ ⟨ start ⟩I ] d
start-Pathβ refl refl = refl

finish-Pathβ : {A : Ty (Γ ▷I) i} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)} {t : Tm (Γ ▷I) A} {D : Ty Γ i} (a : t [ ⟨ finish ⟩I ] refl ≡ y)
  (d : D ≡ A [ ⟨ finish ⟩I ]T) → y [ id ] d ≡ t [ ⟨ finish ⟩I ] d
finish-Pathβ refl refl = refl

Upβ-Upη : {A D E : Ty Γ i} {X Y : Ty Γ (suc i)} {t : Tm Γ X} (e : X ≡ Up A) (d : D ≡ A) (a : Y ≡ X) (e' : Y ≡ Up D) (d' : E ≡ D) →
  lower {A = D} (t [ id ] a) e' d' ≡ lower {A = A} t e d [ id ] d'
Upβ-Upη refl refl refl e' refl = refl

Upη-Upβ : {A D : Ty Γ i} {X Y : Ty Γ (suc i)} {t : Tm Γ A} (e : X ≡ Up A) (d : D ≡ A) (a : Y ≡ X) (e' : Y ≡ Up D) →
  raise {A = A} t e [ id ] a ≡ raise {A = D} (t [ id ] d) e'
Upη-Upβ refl refl refl e' = refl

Markedβ-Markedη : {m : Nat} {A D E : Ty Γ i} {X Y : Ty Γ i} {t : Tm Γ X} (e : X ≡ Marked m A) (d : D ≡ A) (a : Y ≡ X) (e' : Y ≡ Marked m D) (d' : E ≡ D) →
  unmark {A = D} (t [ id ] a) e' d' ≡ unmark {A = A} t e d [ id ] d'
Markedβ-Markedη refl refl refl e' refl = refl

Markedη-Markedβ : {m : Nat} {A D : Ty Γ i} {X Y : Ty Γ i} {t : Tm Γ A} (e : X ≡ Marked m A) (d : D ≡ A) (a : Y ≡ X) (e' : Y ≡ Marked m D) →
  mark {A = A} t e [ id ] a ≡ mark {A = D} (t [ id ] d) e'
Markedη-Markedβ refl refl refl e' = refl

split-both : {A C : Ty Γ i} {t u : Tm (Γ ▷F finish) (A [ pF ]T)} (a : t [ pF ] refl ≡ u [ second ] refl) (e : C ≡ A) →
  t [ id ,F refl ] e ≡ u [ id ,F refl ] e
split-both a refl = cong (λ v → v [ (id ,F refl) ,F refl ] refl) a

-- A place that stays the same along a line is written in another way when it is replaced. What is reached everywhere on the line is still that place.
always-same-at : {r : Int Δ} (σ : Sub Γ Δ) → always (r [ σ ∘ pI ]I) ≡ r [ σ ]I
always-same-at {r = r} σ = always-same {r = r [ σ ]I}

always-opposite-same-at : {r : Int Δ} (σ : Sub Γ Δ) → always (opposite (r [ σ ∘ pI ]I)) ≡ opposite (r [ σ ]I)
always-opposite-same-at {r = r} σ = always-opposite-same {r = r [ σ ]I}

always-always : {r : Int (Γ ▷I)} → always (always (r [ pI ↑I ]I)) ≡ always r
always-always {r = r} = always-same {r = always r}

always-opposite-always : {r : Int (Γ ▷I)} → always (opposite (always (r [ pI ↑I ]I))) ≡ opposite (always r)
always-opposite-always {r = r} = always-opposite-same {r = always r}

always-at-ends : {k : Int Γ} → always (at-ends (k [ pI ]I)) ≡ at-ends k
always-at-ends {k = k} = always-same {r = at-ends k}

always-opposite-at-ends : {k : Int Γ} → always (opposite (at-ends (k [ pI ]I))) ≡ opposite (at-ends k)
always-opposite-at-ends {k = k} = always-opposite-same {r = at-ends k}

always-or-ends : {r k : Int Γ} → always (or-ends (r [ pI ]I) (k [ pI ]I)) ≡ or-ends r k
always-or-ends {r = r} {k} = always-same {r = or-ends r k}

always-opposite-or-ends : {r k : Int Γ} → always (opposite (or-ends (r [ pI ]I) (k [ pI ]I))) ≡ opposite (or-ends r k)
always-opposite-or-ends {r = r} {k} = always-opposite-same {r = or-ends r k}

always-turned : {k : Int Γ} → always (turned (k [ pI ]I)) ≡ turned k
always-turned {k = k} = always-same {r = turned k}

always-opposite-turned : {k : Int Γ} → always (opposite (turned (k [ pI ]I))) ≡ opposite (turned k)
always-opposite-turned {k = k} = always-opposite-same {r = turned k}
