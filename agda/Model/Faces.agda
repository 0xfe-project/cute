open import Model.Sorts
import Model.Substitutions as V
import Model.Contexts as W
import Model.Places as R

module Model.Faces (S : Sorts) (K : V.Substitutions S) (L : W.Contexts S K) (P : R.Places S K L) where

open import Equality
open import Syntax.Contexts
open import Syntax.Faces
open import Syntax.Places
open Sorts S
open V S
open Substitutions K
open W S K
open Contexts L
open R S K L
open Places P

record Faces : Setω₁ where
  infixl 5 _▷Fᴹ_ _,Fᴹ_
  field
    _▷Fᴹ_ : (Γᴹ : Conᴹ Γ) → Intᴹ Γᴹ r → Conᴹ (Γ ▷F r)
    pFᴹ : Subᴹ (Γᴹ ▷Fᴹ rᴹ) Γᴹ pF
    on-faceᴹ : {rᴹ : Intᴹ Γᴹ r} → rᴹ [ pFᴹ {rᴹ = rᴹ} ]Iᴹ is-place finishᴹ
    _,Fᴹ_ : {rᴹ : Intᴹ Γᴹ r} (σᴹ : Subᴹ Δᴹ Γᴹ σ) (e : rᴹ [ σᴹ ]Iᴹ is-place finishᴹ) → Subᴹ Δᴹ (Γᴹ ▷Fᴹ rᴹ) (σ ,F fstω e)
    ,F∘ᴹ : {rᴹ : Intᴹ Γᴹ r} {σᴹ : Subᴹ Δᴹ Γᴹ σ} {δᴹ : Subᴹ Θᴹ Δᴹ δ} (e : rᴹ [ σᴹ ]Iᴹ is-place finishᴹ) (e' : rᴹ [ σᴹ ∘ᴹ δᴹ ]Iᴹ is-place finishᴹ) →
      _,Fᴹ_ {rᴹ = rᴹ} σᴹ e ∘ᴹ δᴹ ≡ω (σᴹ ∘ᴹ δᴹ) ,Fᴹ e'
    pF∘ᴹ : {rᴹ : Intᴹ Γᴹ r} {σᴹ : Subᴹ Δᴹ Γᴹ σ} (e : rᴹ [ σᴹ ]Iᴹ is-place finishᴹ) → pFᴹ ∘ᴹ (_,Fᴹ_ {rᴹ = rᴹ} σᴹ e) ≡ω σᴹ
    pqFᴹ : {rᴹ : Intᴹ Γᴹ r} (e : rᴹ [ pFᴹ {rᴹ = rᴹ} ]Iᴹ is-place finishᴹ) → _,Fᴹ_ {rᴹ = rᴹ} pFᴹ e ≡ω idᴹ
    pqF∘ᴹ : {rᴹ : Intᴹ Γᴹ r} {σᴹ : Subᴹ Δᴹ (Γᴹ ▷Fᴹ rᴹ) σ} (e : rᴹ [ pFᴹ ∘ᴹ σᴹ ]Iᴹ is-place finishᴹ) → _,Fᴹ_ {rᴹ = rᴹ} (pFᴹ ∘ᴹ σᴹ) e ≡ω σᴹ

  -- What has to be known to go where a second place is at the finish too
  Second : {Γᴹ : Conᴹ Γ} {r s : Int Γ} → Intᴹ Γᴹ r → Intᴹ Γᴹ s → Prop
  Second rᴹ sᴹ = sᴹ [ pFᴹ {rᴹ = rᴹ} ∘ᴹ pFᴹ {rᴹ = sᴹ [ pFᴹ {rᴹ = rᴹ} ]Iᴹ} ]Iᴹ is-place finishᴹ

  secondᴹ : {rᴹ : Intᴹ Γᴹ r} {sᴹ : Intᴹ Γᴹ s} → Second rᴹ sᴹ → Subᴹ (Γᴹ ▷Fᴹ rᴹ ▷Fᴹ sᴹ [ pFᴹ ]Iᴹ) (Γᴹ ▷Fᴹ sᴹ) second
  secondᴹ m = (pFᴹ ∘ᴹ pFᴹ) ,Fᴹ m

  Keeps : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {r : Int Γ} {σ : Sub Δ Γ} → Intᴹ Γᴹ r → Subᴹ Δᴹ Γᴹ σ → Prop
  Keeps rᴹ σᴹ = rᴹ [ σᴹ ∘ᴹ pFᴹ {rᴹ = rᴹ [ σᴹ ]Iᴹ} ]Iᴹ is-place finishᴹ

  upF : {rᴹ : Intᴹ Γᴹ r} (σᴹ : Subᴹ Δᴹ Γᴹ σ) → Keeps rᴹ σᴹ →
    Subᴹ (Δᴹ ▷Fᴹ rᴹ [ σᴹ ]Iᴹ) (Γᴹ ▷Fᴹ rᴹ) (σ ↑F)
  upF σᴹ k = (σᴹ ∘ᴹ pFᴹ) ,Fᴹ k

  Twice : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} (Aᴹ : Tyᴹ Γᴹ i A) {r s : Int Γ} (rᴹ : Intᴹ Γᴹ r) (sᴹ : Intᴹ Γᴹ s) → Prop
  Twice Aᴹ rᴹ sᴹ = Aᴹ [ pFᴹ {rᴹ = rᴹ} ∘ᴹ pFᴹ {rᴹ = sᴹ [ pFᴹ {rᴹ = rᴹ} ]Iᴹ} ]Tᴹ is Aᴹ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ [ pFᴹ {rᴹ = sᴹ [ pFᴹ {rᴹ = rᴹ} ]Iᴹ} ]Tᴹ

  Across : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} (Aᴹ : Tyᴹ Γᴹ i A) {r s : Int Γ} (rᴹ : Intᴹ Γᴹ r) (sᴹ : Intᴹ Γᴹ s) → Second rᴹ sᴹ → Prop
  Across Aᴹ rᴹ sᴹ m = Aᴹ [ pFᴹ {rᴹ = rᴹ} ∘ᴹ pFᴹ {rᴹ = sᴹ [ pFᴹ {rᴹ = rᴹ} ]Iᴹ} ]Tᴹ is Aᴹ [ pFᴹ {rᴹ = sᴹ} ]Tᴹ [ secondᴹ {rᴹ = rᴹ} {sᴹ} m ]Tᴹ

  -- The two parts are the same where both places are at the finish.
  Meet : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} (Aᴹ : Tyᴹ Γᴹ i A) {r s : Int Γ} (rᴹ : Intᴹ Γᴹ r) (sᴹ : Intᴹ Γᴹ s)
    {t : Tm (Γ ▷F r) (A [ pF ]T)} {u : Tm (Γ ▷F s) (A [ pF ]T)} (tᴹ : Tmᴹ (Γᴹ ▷Fᴹ rᴹ) (Aᴹ [ pFᴹ ]Tᴹ) t) (uᴹ : Tmᴹ (Γᴹ ▷Fᴹ sᴹ) (Aᴹ [ pFᴹ ]Tᴹ) u)
    (m : Second rᴹ sᴹ) → Twice Aᴹ rᴹ sᴹ → Across Aᴹ rᴹ sᴹ m → Prop
  Meet {Γ = Γ} {Γᴹ = Γᴹ} {A} Aᴹ {r} {s} rᴹ sᴹ tᴹ uᴹ m c d =
    _≡ω_ {A = Σω (Tm (Γ ▷F r ▷F s [ pF ]I) (A [ pF ∘ pF ]T)) (Tmᴹ (Γᴹ ▷Fᴹ rᴹ ▷Fᴹ sᴹ [ pFᴹ ]Iᴹ) (Aᴹ [ pFᴹ ∘ᴹ pFᴹ ]Tᴹ))}
      (_ , tᴹ [ pFᴹ ]ᴹ c) (_ , uᴹ [ secondᴹ {rᴹ = rᴹ} {sᴹ} m ]ᴹ d)

  field
    splitᴹ : {Γ : Con} {Γᴹ : Conᴹ Γ} {A C : Ty Γ i} {r s : Int Γ} {t : Tm (Γ ▷F r) (A [ pF ]T)} {u : Tm (Γ ▷F s) (A [ pF ]T)}
      {Aᴹ : Tyᴹ Γᴹ i A} {Cᴹ : Tyᴹ Γᴹ i C} {rᴹ : Intᴹ Γᴹ r} {sᴹ : Intᴹ Γᴹ s} (h : rᴹ ∪ᴹ sᴹ is-place finishᴹ)
      (tᴹ : Tmᴹ (Γᴹ ▷Fᴹ rᴹ) (Aᴹ [ pFᴹ ]Tᴹ) t) (uᴹ : Tmᴹ (Γᴹ ▷Fᴹ sᴹ) (Aᴹ [ pFᴹ ]Tᴹ) u)
      (m : Second rᴹ sᴹ) (c : Twice Aᴹ rᴹ sᴹ) (d : Across Aᴹ rᴹ sᴹ m) (a : Meet Aᴹ rᴹ sᴹ tᴹ uᴹ m c d) (e : Cᴹ is Aᴹ) → Tmᴹ Γᴹ Cᴹ (split {A = A} {r} {s} (fstω h) t u (fstω a) (fstω e))
    split[]ᴹ : {Γ : Con} {Γᴹ : Conᴹ Γ} {A C : Ty Γ i} {r s : Int Γ} {t : Tm (Γ ▷F r) (A [ pF ]T)} {u : Tm (Γ ▷F s) (A [ pF ]T)}
      {Aᴹ : Tyᴹ Γᴹ i A} {Cᴹ : Tyᴹ Γᴹ i C} {rᴹ : Intᴹ Γᴹ r} {sᴹ : Intᴹ Γᴹ s} (h : rᴹ ∪ᴹ sᴹ is-place finishᴹ)
      (tᴹ : Tmᴹ (Γᴹ ▷Fᴹ rᴹ) (Aᴹ [ pFᴹ ]Tᴹ) t) (uᴹ : Tmᴹ (Γᴹ ▷Fᴹ sᴹ) (Aᴹ [ pFᴹ ]Tᴹ) u)
      (m : Second rᴹ sᴹ) (c : Twice Aᴹ rᴹ sᴹ) (d : Across Aᴹ rᴹ sᴹ m) (a : Meet Aᴹ rᴹ sᴹ tᴹ uᴹ m c d) (e : Cᴹ is Aᴹ)
      {Δ : Con} {Δᴹ : Conᴹ Δ} {σ : Sub Δ Γ} {σᴹ : Subᴹ Δᴹ Γᴹ σ} {X : Ty Δ i} {Xᴹ : Tyᴹ Δᴹ i X} (e' : Xᴹ is Cᴹ [ σᴹ ]Tᴹ)
      (h' : rᴹ [ σᴹ ]Iᴹ ∪ᴹ sᴹ [ σᴹ ]Iᴹ is-place finishᴹ) (k : Keeps rᴹ σᴹ) (l : Keeps sᴹ σᴹ)
      (v : Aᴹ [ σᴹ ]Tᴹ [ pFᴹ ]Tᴹ is Aᴹ [ pFᴹ ]Tᴹ [ upF {rᴹ = rᴹ} σᴹ k ]Tᴹ) (w : Aᴹ [ σᴹ ]Tᴹ [ pFᴹ ]Tᴹ is Aᴹ [ pFᴹ ]Tᴹ [ upF {rᴹ = sᴹ} σᴹ l ]Tᴹ)
      (m' : Second (rᴹ [ σᴹ ]Iᴹ) (sᴹ [ σᴹ ]Iᴹ)) (c' : Twice (Aᴹ [ σᴹ ]Tᴹ) (rᴹ [ σᴹ ]Iᴹ) (sᴹ [ σᴹ ]Iᴹ))
      (d' : Across (Aᴹ [ σᴹ ]Tᴹ) (rᴹ [ σᴹ ]Iᴹ) (sᴹ [ σᴹ ]Iᴹ) m')
      (a' : Meet (Aᴹ [ σᴹ ]Tᴹ) (rᴹ [ σᴹ ]Iᴹ) (sᴹ [ σᴹ ]Iᴹ) (tᴹ [ upF {rᴹ = rᴹ} σᴹ k ]ᴹ v) (uᴹ [ upF {rᴹ = sᴹ} σᴹ l ]ᴹ w) m' c' d')
      (e'' : Xᴹ is Aᴹ [ σᴹ ]Tᴹ) →
      splitᴹ {Aᴹ = Aᴹ} {Cᴹ} {rᴹ} {sᴹ} h tᴹ uᴹ m c d a e [ σᴹ ]ᴹ e' ≡ω
        splitᴹ {Aᴹ = Aᴹ [ σᴹ ]Tᴹ} {Xᴹ} {rᴹ [ σᴹ ]Iᴹ} {sᴹ [ σᴹ ]Iᴹ} h' (tᴹ [ upF {rᴹ = rᴹ} σᴹ k ]ᴹ v) (uᴹ [ upF {rᴹ = sᴹ} σᴹ l ]ᴹ w) m' c' d' a' e''
    split-firstᴹ : {Γ : Con} {Γᴹ : Conᴹ Γ} {A C : Ty Γ i} {r s : Int Γ} {t : Tm (Γ ▷F r) (A [ pF ]T)} {u : Tm (Γ ▷F s) (A [ pF ]T)}
      {Aᴹ : Tyᴹ Γᴹ i A} {Cᴹ : Tyᴹ Γᴹ i C} {rᴹ : Intᴹ Γᴹ r} {sᴹ : Intᴹ Γᴹ s} (h : rᴹ ∪ᴹ sᴹ is-place finishᴹ)
      (tᴹ : Tmᴹ (Γᴹ ▷Fᴹ rᴹ) (Aᴹ [ pFᴹ ]Tᴹ) t) (uᴹ : Tmᴹ (Γᴹ ▷Fᴹ sᴹ) (Aᴹ [ pFᴹ ]Tᴹ) u)
      (m : Second rᴹ sᴹ) (c : Twice Aᴹ rᴹ sᴹ) (d : Across Aᴹ rᴹ sᴹ m) (a : Meet Aᴹ rᴹ sᴹ tᴹ uᴹ m c d) (e : Cᴹ is Aᴹ)
      (f : rᴹ [ idᴹ ]Iᴹ is-place finishᴹ) (e' : Cᴹ is Aᴹ [ pFᴹ ]Tᴹ [ _,Fᴹ_ {rᴹ = rᴹ} idᴹ f ]Tᴹ) →
      _≡ω_ {A = Σω (Tm Γ C) (Tmᴹ Γᴹ Cᴹ)} (_ , splitᴹ {Aᴹ = Aᴹ} {Cᴹ} {rᴹ} {sᴹ} h tᴹ uᴹ m c d a e) (_ , tᴹ [ _,Fᴹ_ {rᴹ = rᴹ} idᴹ f ]ᴹ e')
    split-secondᴹ : {Γ : Con} {Γᴹ : Conᴹ Γ} {A C : Ty Γ i} {r s : Int Γ} {t : Tm (Γ ▷F r) (A [ pF ]T)} {u : Tm (Γ ▷F s) (A [ pF ]T)}
      {Aᴹ : Tyᴹ Γᴹ i A} {Cᴹ : Tyᴹ Γᴹ i C} {rᴹ : Intᴹ Γᴹ r} {sᴹ : Intᴹ Γᴹ s} (h : rᴹ ∪ᴹ sᴹ is-place finishᴹ)
      (tᴹ : Tmᴹ (Γᴹ ▷Fᴹ rᴹ) (Aᴹ [ pFᴹ ]Tᴹ) t) (uᴹ : Tmᴹ (Γᴹ ▷Fᴹ sᴹ) (Aᴹ [ pFᴹ ]Tᴹ) u)
      (m : Second rᴹ sᴹ) (c : Twice Aᴹ rᴹ sᴹ) (d : Across Aᴹ rᴹ sᴹ m) (a : Meet Aᴹ rᴹ sᴹ tᴹ uᴹ m c d) (e : Cᴹ is Aᴹ)
      (f : sᴹ [ idᴹ ]Iᴹ is-place finishᴹ) (e' : Cᴹ is Aᴹ [ pFᴹ ]Tᴹ [ _,Fᴹ_ {rᴹ = sᴹ} idᴹ f ]Tᴹ) →
      _≡ω_ {A = Σω (Tm Γ C) (Tmᴹ Γᴹ Cᴹ)} (_ , splitᴹ {Aᴹ = Aᴹ} {Cᴹ} {rᴹ} {sᴹ} h tᴹ uᴹ m c d a e) (_ , uᴹ [ _,Fᴹ_ {rᴹ = sᴹ} idᴹ f ]ᴹ e')
    split-sameᴹ : {Γ : Con} {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {r s : Int Γ} {t : Tm Γ A} {Aᴹ : Tyᴹ Γᴹ i A} {rᴹ : Intᴹ Γᴹ r} {sᴹ : Intᴹ Γᴹ s}
      (h : rᴹ ∪ᴹ sᴹ is-place finishᴹ) (tᴹ : Tmᴹ Γᴹ Aᴹ t) (m : Second rᴹ sᴹ) (c : Twice Aᴹ rᴹ sᴹ) (d : Across Aᴹ rᴹ sᴹ m)
      (a : Meet Aᴹ rᴹ sᴹ (tᴹ [ pFᴹ ]ᴹ refl) (tᴹ [ pFᴹ ]ᴹ refl) m c d) →
      _≡ω_ {A = Σω (Tm Γ A) (Tmᴹ Γᴹ Aᴹ)}
        (_ , splitᴹ {Aᴹ = Aᴹ} {Aᴹ} {rᴹ} {sᴹ} h (tᴹ [ pFᴹ ]ᴹ refl) (tᴹ [ pFᴹ ]ᴹ refl) m c d a refl) (t , tᴹ)
    absurdᴹ : (e : startᴹ {Γᴹ = Γᴹ} is-place finishᴹ) (Aᴹ : Tyᴹ Γᴹ i A) → Tmᴹ Γᴹ Aᴹ (absurd (fstω e) A)
    absurd-anyᴹ : {Aᴹ : Tyᴹ Γᴹ i A} (e : startᴹ {Γᴹ = Γᴹ} is-place finishᴹ) (tᴹ : Tmᴹ Γᴹ Aᴹ t) →
      _≡ω_ {A = Σω (Tm Γ A) (Tmᴹ Γᴹ Aᴹ)} (_ , absurdᴹ e Aᴹ) (t , tᴹ)
