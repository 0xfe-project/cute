import Cubes.Decisions

module Valued.Ways (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Terms.Ways using (forth; arrive; Meeting; compose; compose-plain; line-problem)
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables
open import Valued.Covering Variables decisions
open import Valued.TwoFaces Variables decisions
open import Valued.GroundedTwo Variables decisions

module _ {Γ : Conᵛ} {i : Nat} (A : Kan (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) (c : Unchangingᵛ A r) where
  forth-lineᵛ : Kan (Γ ▷Iᵛ ▷Iᵛ) i
  forth-lineᵛ = A [ (pIᵛ ∘ᵛ pIᵛ) ,Iᵛ (qI [ pI ]I ∩ qI) ]ᴷᵛ

  forth-unchangingᵛ : Unchangingᵛ forth-lineᵛ (r [ pI ]I ∪ opposite qI)
  forth-unchangingᵛ = unchanging-bothᵛ {A = forth-lineᵛ} {r [ pI ]I} {opposite qI}
    (congω (_[ _,Fᵛ_ {r = r} (pIᵛ ∘ᵛ pFᵛ {r = r [ pI ]I} ∘ᵛ pIᵛ) (cong (_[ pI ]I) (on-face {r = r [ pI ]I})) ,Iᵛ (qI [ pF ∘ pI ]I ∩ qI) ]ᴷᵛ) c)
    (congω₀ (λ k → A [ (pIᵛ ∘ᵛ pFᵛ {r = opposite qI} ∘ᵛ pIᵛ) ,Iᵛ (opposite (k [ pI ]I) ∩ qI) ]ᴷᵛ) (on-face {r = opposite qI}))

  opaque
    forthᵛ : Tmᵛ Γ (type-of A [ ⟨ start ⟩Iᵛ ]ᵛᵀ) → Tmᵛ (Γ ▷Iᵛ) (type-of A)
    forthᵛ t = transpᵛ forth-lineᵛ (r [ pI ]I ∪ opposite qI) forth-unchangingᵛ (t [ pIᵛ ]ᵛ refl) refl

    syn-forth : {t : Tmᵛ Γ (type-of A [ ⟨ start ⟩Iᵛ ]ᵛᵀ)} → ⌊ forthᵛ t ⌋ᵗ ≡ forth ⌊ type-of A ⌋ᵀ r (syn-unchanging {A = A} {r} c) ⌊ t ⌋ᵗ
    syn-forth = refl

    forth-startᵛ : (t : Tmᵛ Γ (type-of A [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) → forthᵛ t [ ⟨ start ⟩Iᵛ ]ᵛ refl ≡ω t
    forth-startᵛ t = transp-reachedᵛ {A = forth-lineᵛ [ ⟨ start ⟩Iᵛ ↑Iᵛ ]ᴷᵛ} refl

    forth-finishᵛ : (t : Tmᵛ Γ (type-of A [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) → forthᵛ t [ ⟨ finish ⟩Iᵛ ]ᵛ refl ≡ω transpᵛ A r c t refl
    forth-finishᵛ t = refl

    forth-staysᵛ : (t : Tmᵛ Γ (type-of A [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) {Δ : Conᵛ} (σ : Subᵛ Δ (Γ ▷Iᵛ)) (f : r [ pI ∘ ⌊ σ ⌋ˢ ]I ≡ finish) (e : type-of A [ σ ]ᵛᵀ ≡ω type-of A [ (pIᵛ ∘ᵛ σ) ,Iᵛ start ]ᵛᵀ) →
      forthᵛ t [ σ ]ᵛ refl ≡ω t [ pIᵛ ∘ᵛ σ ]ᵛ e
    forth-staysᵛ t σ f e = transp-reachedᵛ {A = forth-lineᵛ [ σ ↑Iᵛ ]ᴷᵛ} (cong (_∪ opposite (qI [ ⌊ σ ⌋ˢ ]I)) f)
  {-# REWRITE syn-forth #-}

opaque
  unfolding forthᵛ

  forth-moved : {Γ Δ : Conᵛ} (A : Kan (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) (c : Unchangingᵛ A r) (t : Tmᵛ Γ (type-of A [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) (σ : Subᵛ Δ Γ) →
    forthᵛ A r c t [ σ ↑Iᵛ ]ᵛ refl ≡ω forthᵛ (A [ σ ↑Iᵛ ]ᴷᵛ) (r [ ⌊ σ ⌋ˢ ]I) (moved-types {A = A} {r} c σ) (t [ σ ]ᵛ refl)
  forth-moved A r c t σ = refl

module _ {Γ : Conᵛ} {i : Nat} (A : Kan (Γ ▷Iᵛ) i) where
  rest-lineᵛ : Kan (Γ ▷Iᵛ ▷Iᵛ) i
  rest-lineᵛ = A [ (pIᵛ ∘ᵛ pIᵛ) ,Iᵛ (qI [ pI ]I ∪ qI) ]ᴷᵛ

  rest-unchangingᵛ : Unchangingᵛ rest-lineᵛ qI
  rest-unchangingᵛ = transω (at-finish qI) (symω (at-finish start))
    where
    at-finish : (k : Int _) → A [ (pIᵛ ∘ᵛ pFᵛ {r = qI} ∘ᵛ pIᵛ) ,Iᵛ (qI [ pF ∘ pI ]I ∪ k) ]ᴷᵛ ≡ω A [ (pIᵛ ∘ᵛ pFᵛ {r = qI} ∘ᵛ pIᵛ) ,Iᵛ finish ]ᴷᵛ
    at-finish k = congω₀ (λ l → A [ (pIᵛ ∘ᵛ pFᵛ {r = qI} ∘ᵛ pIᵛ) ,Iᵛ (l [ pI ]I ∪ k) ]ᴷᵛ) {qI [ pF ]I} {finish} (on-face {r = qI})

  opaque
    arriveᵛ : Tmᵛ (Γ ▷Iᵛ) (type-of A) → Tmᵛ (Γ ▷Iᵛ) (type-of A [ ⟨ finish ⟩Iᵛ ∘ᵛ pIᵛ ]ᵛᵀ)
    arriveᵛ v = transpᵛ rest-lineᵛ qI rest-unchangingᵛ v refl

    syn-arrive : {v : Tmᵛ (Γ ▷Iᵛ) (type-of A)} → ⌊ arriveᵛ v ⌋ᵗ ≡ arrive ⌊ type-of A ⌋ᵀ ⌊ v ⌋ᵗ
    syn-arrive = refl

    arrive-startᵛ : (v : Tmᵛ (Γ ▷Iᵛ) (type-of A)) → arriveᵛ v [ ⟨ start ⟩Iᵛ ]ᵛ refl ≡ω transpᵛ A start (unchanging-nowhereᵛ {A = A}) (v [ ⟨ start ⟩Iᵛ ]ᵛ refl) refl
    arrive-startᵛ v = refl

    arrive-finishᵛ : (v : Tmᵛ (Γ ▷Iᵛ) (type-of A)) → arriveᵛ v [ ⟨ finish ⟩Iᵛ ]ᵛ refl ≡ω v [ ⟨ finish ⟩Iᵛ ]ᵛ refl
    arrive-finishᵛ v = transp-reachedᵛ {A = rest-lineᵛ [ ⟨ finish ⟩Iᵛ ↑Iᵛ ]ᴷᵛ} refl
  {-# REWRITE syn-arrive #-}

opaque
  unfolding arriveᵛ

  arrive-moved : {Γ Δ : Conᵛ} (A : Kan (Γ ▷Iᵛ) i) (v : Tmᵛ (Γ ▷Iᵛ) (type-of A)) (σ : Subᵛ Δ Γ) → arriveᵛ A v [ σ ↑Iᵛ ]ᵛ refl ≡ω arriveᵛ (A [ σ ↑Iᵛ ]ᴷᵛ) (v [ σ ↑Iᵛ ]ᵛ refl)
  arrive-moved A v σ = refl

record Meetingᵛ {Γ : Conᵛ} {i : Nat} (A : Kan Γ i) (r o : Int ⌊ Γ ⌋) (x : Tmᵛ (Γ ▷Fᵛ r ▷Iᵛ) (type-of A [ pFᵛ {r = r} ∘ᵛ pIᵛ ]ᵛᵀ)) (y : Tmᵛ (Γ ▷Fᵛ o ▷Iᵛ) (type-of A [ pFᵛ {r = o} ∘ᵛ pIᵛ ]ᵛᵀ))
    (a : Tmᵛ Γ (type-of A)) : Propω₁ where
  constructor meetingᵛ
  field
    x-start : a [ pFᵛ {r = r} ]ᵛ refl ≡ω x [ ⟨ start ⟩Iᵛ ]ᵛ refl
    y-start : a [ pFᵛ {r = o} ]ᵛ refl ≡ω y [ ⟨ start ⟩Iᵛ ]ᵛ refl
    meet : ∀ {Δ} (σ : Subᵛ Δ Γ) (k : Int ⌊ Δ ⌋) (f : r [ ⌊ σ ⌋ˢ ]I ≡ finish) (g : o [ ⌊ σ ⌋ˢ ]I ≡ finish) → x [ _,Fᵛ_ {r = r} σ f ,Iᵛ k ]ᵛ refl ≡ω y [ _,Fᵛ_ {r = o} σ g ,Iᵛ k ]ᵛ refl

on-line-sideᵛ : {Γᵛ : Conᵛ} (r : Int ⌊ Γᵛ ⌋) → Subᵛ (Γᵛ ▷Iᵛ ▷Fᵛ r [ pI ]I) (Γᵛ ▷Fᵛ r ▷Iᵛ)
on-line-sideᵛ r = _,Fᵛ_ {r = r} (pIᵛ ∘ᵛ pFᵛ {r = r [ pI ]I}) on-face ,Iᵛ (qI [ pF ]I)

module _ {Γ : Conᵛ} {i : Nat} (A : Kan Γ i) (r o : Int ⌊ Γ ⌋) (x : Tmᵛ (Γ ▷Fᵛ r ▷Iᵛ) (type-of A [ pFᵛ {r = r} ∘ᵛ pIᵛ ]ᵛᵀ)) (y : Tmᵛ (Γ ▷Fᵛ o ▷Iᵛ) (type-of A [ pFᵛ {r = o} ∘ᵛ pIᵛ ]ᵛᵀ))
    (a : Tmᵛ Γ (type-of A)) (w : Meetingᵛ A r o x y a) where
  line-problemᵛ : Problemᵛ A {r} {r [ pI ]I} refl o (x [ on-line-sideᵛ r ]ᵛ refl) y a
  line-problemᵛ = problemᵛ (Meetingᵛ.x-start w) (Meetingᵛ.y-start w) λ σ f g → Meetingᵛ.meet w (pIᵛ ∘ᵛ σ) (qI [ ⌊ σ ⌋ˢ ]I) f g

  opaque
    composeᵛ : Tmᵛ Γ (type-of A)
    composeᵛ = gcomp₂ᵛ A {r} {r [ pI ]I} refl o (x [ on-line-sideᵛ r ]ᵛ refl) y a line-problemᵛ

    compose-first : ∀ {Δ} (σ : Subᵛ Δ Γ) (f : r [ ⌊ σ ⌋ˢ ]I ≡ finish) → composeᵛ [ σ ]ᵛ refl ≡ω x [ _,Fᵛ_ {r = r} σ f ,Iᵛ finish ]ᵛ refl
    compose-first σ f = gcomp₂-first A {r} {r [ pI ]I} refl o (x [ on-line-sideᵛ r ]ᵛ refl) y a line-problemᵛ σ f

    compose-second : ∀ {Δ} (σ : Subᵛ Δ Γ) (g : o [ ⌊ σ ⌋ˢ ]I ≡ finish) → composeᵛ [ σ ]ᵛ refl ≡ω y [ _,Fᵛ_ {r = o} σ g ,Iᵛ finish ]ᵛ refl
    compose-second σ g = gcomp₂-second A {r} {r [ pI ]I} refl o (x [ on-line-sideᵛ r ]ᵛ refl) y a line-problemᵛ σ g

    syn-compose : (w' : Meeting ⌊ type-of A ⌋ᵀ r o ⌊ x ⌋ᵗ ⌊ y ⌋ᵗ ⌊ a ⌋ᵗ) → ⌊ composeᵛ ⌋ᵗ ≡ compose ⌊ type-of A ⌋ᵀ r o ⌊ x ⌋ᵗ ⌊ y ⌋ᵗ ⌊ a ⌋ᵗ w'
    syn-compose w' = syn-gcomp₂ A {r} {r [ pI ]I} refl o (x [ on-line-sideᵛ r ]ᵛ refl) y a line-problemᵛ (line-problem ⌊ type-of A ⌋ᵀ r o ⌊ x ⌋ᵗ ⌊ y ⌋ᵗ ⌊ a ⌋ᵗ w')

same-compose : {Γ : Conᵛ} (A : Kan Γ i) (r o : Int ⌊ Γ ⌋) {x x' : Tmᵛ (Γ ▷Fᵛ r ▷Iᵛ) (type-of A [ pFᵛ {r = r} ∘ᵛ pIᵛ ]ᵛᵀ)} {y y' : Tmᵛ (Γ ▷Fᵛ o ▷Iᵛ) (type-of A [ pFᵛ {r = o} ∘ᵛ pIᵛ ]ᵛᵀ)} {a a' : Tmᵛ Γ (type-of A)} →
  x ≡ω x' → y ≡ω y' → a ≡ω a' → (w : Meetingᵛ A r o x y a) (w' : Meetingᵛ A r o x' y' a') → composeᵛ A r o x y a w ≡ω composeᵛ A r o x' y' a' w'
same-compose A r o refl refl refl w w' = refl

opaque
  unfolding composeᵛ

  compose-moved : {Γ Δ : Conᵛ} (A : Kan Γ i) (r o : Int ⌊ Γ ⌋) (x : Tmᵛ (Γ ▷Fᵛ r ▷Iᵛ) (type-of A [ pFᵛ {r = r} ∘ᵛ pIᵛ ]ᵛᵀ)) (y : Tmᵛ (Γ ▷Fᵛ o ▷Iᵛ) (type-of A [ pFᵛ {r = o} ∘ᵛ pIᵛ ]ᵛᵀ)) (a : Tmᵛ Γ (type-of A))
    (w : Meetingᵛ A r o x y a) (σ : Subᵛ Δ Γ) (w' : Meetingᵛ (A [ σ ]ᴷᵛ) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) (x [ _↑Fᵛ {r = r} σ ↑Iᵛ ]ᵛ refl) (y [ _↑Fᵛ {r = o} σ ↑Iᵛ ]ᵛ refl) (a [ σ ]ᵛ refl)) →
    composeᵛ A r o x y a w [ σ ]ᵛ refl ≡ω composeᵛ (A [ σ ]ᴷᵛ) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) (x [ _↑Fᵛ {r = r} σ ↑Iᵛ ]ᵛ refl) (y [ _↑Fᵛ {r = o} σ ↑Iᵛ ]ᵛ refl) (a [ σ ]ᵛ refl) w'
  compose-moved A r o x y a w σ w' = gcomp₂-moved A {r} {r [ pI ]I} refl o (x [ on-line-sideᵛ r ]ᵛ refl) y a (line-problemᵛ A r o x y a w) σ
    (line-problemᵛ (A [ σ ]ᴷᵛ) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) (x [ _↑Fᵛ {r = r} σ ↑Iᵛ ]ᵛ refl) (y [ _↑Fᵛ {r = o} σ ↑Iᵛ ]ᵛ refl) (a [ σ ]ᵛ refl) w')

-- The same without staying at the base where no side is reached
module _ {Γ : Conᵛ} {i : Nat} (A : Kan Γ i) (r o : Int ⌊ Γ ⌋) (x : Tmᵛ (Γ ▷Fᵛ r ▷Iᵛ) (type-of A [ pFᵛ {r = r} ∘ᵛ pIᵛ ]ᵛᵀ)) (y : Tmᵛ (Γ ▷Fᵛ o ▷Iᵛ) (type-of A [ pFᵛ {r = o} ∘ᵛ pIᵛ ]ᵛᵀ))
    (a : Tmᵛ Γ (type-of A)) (w : Meetingᵛ A r o x y a) where
  opaque
    compose-plainᵛ : Tmᵛ Γ (type-of A)
    compose-plainᵛ = comp₂ᵛ A {r} {r [ pI ]I} refl o (x [ on-line-sideᵛ r ]ᵛ refl) y a (line-problemᵛ A r o x y a w)

    compose-plain-firstᵛ : ∀ {Δ} (σ : Subᵛ Δ Γ) (f : r [ ⌊ σ ⌋ˢ ]I ≡ finish) → compose-plainᵛ [ σ ]ᵛ refl ≡ω x [ _,Fᵛ_ {r = r} σ f ,Iᵛ finish ]ᵛ refl
    compose-plain-firstᵛ σ f = comp₂-first A {r} {r [ pI ]I} refl o (x [ on-line-sideᵛ r ]ᵛ refl) y a (line-problemᵛ A r o x y a w) σ f

    compose-plain-secondᵛ : ∀ {Δ} (σ : Subᵛ Δ Γ) (g : o [ ⌊ σ ⌋ˢ ]I ≡ finish) → compose-plainᵛ [ σ ]ᵛ refl ≡ω y [ _,Fᵛ_ {r = o} σ g ,Iᵛ finish ]ᵛ refl
    compose-plain-secondᵛ σ g = comp₂-second A {r} {r [ pI ]I} refl o (x [ on-line-sideᵛ r ]ᵛ refl) y a (line-problemᵛ A r o x y a w) σ g

    syn-compose-plain : (w' : Meeting ⌊ type-of A ⌋ᵀ r o ⌊ x ⌋ᵗ ⌊ y ⌋ᵗ ⌊ a ⌋ᵗ) → ⌊ compose-plainᵛ ⌋ᵗ ≡ compose-plain ⌊ type-of A ⌋ᵀ r o ⌊ x ⌋ᵗ ⌊ y ⌋ᵗ ⌊ a ⌋ᵗ w'
    syn-compose-plain w' = syn-comp₂ A {r} {r [ pI ]I} refl o (x [ on-line-sideᵛ r ]ᵛ refl) y a (line-problemᵛ A r o x y a w) (line-problem ⌊ type-of A ⌋ᵀ r o ⌊ x ⌋ᵗ ⌊ y ⌋ᵗ ⌊ a ⌋ᵗ w')

opaque
  unfolding compose-plainᵛ

  compose-plain-moved : {Γ Δ : Conᵛ} (A : Kan Γ i) (r o : Int ⌊ Γ ⌋) (x : Tmᵛ (Γ ▷Fᵛ r ▷Iᵛ) (type-of A [ pFᵛ {r = r} ∘ᵛ pIᵛ ]ᵛᵀ)) (y : Tmᵛ (Γ ▷Fᵛ o ▷Iᵛ) (type-of A [ pFᵛ {r = o} ∘ᵛ pIᵛ ]ᵛᵀ)) (a : Tmᵛ Γ (type-of A))
    (w : Meetingᵛ A r o x y a) (σ : Subᵛ Δ Γ) (w' : Meetingᵛ (A [ σ ]ᴷᵛ) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) (x [ _↑Fᵛ {r = r} σ ↑Iᵛ ]ᵛ refl) (y [ _↑Fᵛ {r = o} σ ↑Iᵛ ]ᵛ refl) (a [ σ ]ᵛ refl)) →
    compose-plainᵛ A r o x y a w [ σ ]ᵛ refl ≡ω compose-plainᵛ (A [ σ ]ᴷᵛ) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) (x [ _↑Fᵛ {r = r} σ ↑Iᵛ ]ᵛ refl) (y [ _↑Fᵛ {r = o} σ ↑Iᵛ ]ᵛ refl) (a [ σ ]ᵛ refl) w'
  compose-plain-moved A r o x y a w σ w' = comp₂-moved A {r} {r [ pI ]I} refl o (x [ on-line-sideᵛ r ]ᵛ refl) y a (line-problemᵛ A r o x y a w) σ
    (line-problemᵛ (A [ σ ]ᴷᵛ) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) (x [ _↑Fᵛ {r = r} σ ↑Iᵛ ]ᵛ refl) (y [ _↑Fᵛ {r = o} σ ↑Iᵛ ]ᵛ refl) (a [ σ ]ᵛ refl) w')
