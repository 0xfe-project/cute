module Syntax.Faces where

open import Equality
open import Syntax.Contexts
open import Syntax.Places

private variable
  r s : Int Γ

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

-- Where sides start and finish that are given on a face r. The face s is r on the line of the sides.
sides-start : {r : Int Γ} {s : Int (Γ ▷I)} → s ≡ r [ pI ]I → Sub (Γ ▷F r) (Γ ▷I ▷F s)
sides-start c = (pF ,I start) ,F trans (cong (_[ pF ,I start ]I) c) on-face

sides-finish : {r : Int Γ} {s : Int (Γ ▷I)} → s ≡ r [ pI ]I → r ≡ finish → Sub Γ (Γ ▷I ▷F s)
sides-finish c f = ⟨ finish ⟩I ,F trans (cong (_[ ⟨ finish ⟩I ]I) c) f
