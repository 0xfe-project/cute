open import Fragment.Model.Sorts
import Fragment.Model.Substitutions as V
import Fragment.Model.Contexts as W

module Fragment.Model.Pairs (S : Sorts) (K : V.Substitutions S) (L : W.Contexts S K) where

open import Equality
open import Fragment.Contexts
open import Fragment.Pairs
open import Terms.Larger
open Sorts S
open V S
open Substitutions K
open W S K
open Contexts L
open import Fragment.Model.Lifting S K L

private variable
  k : Nat

record Pairs : Setω₁ where
  field
    Σᴹ : (Aᴹ : Tyᴹ Γᴹ i A) → Tyᴹ (Γᴹ ▷ᴹ Aᴹ) j B → (s : k ≡ larger i j) → Tyᴹ Γᴹ k (Σ A B s)
    pairᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ (Γᴹ ▷ᴹ Aᴹ) j B} {s : k ≡ larger i j} (tᴹ : Tmᴹ Γᴹ Aᴹ t) (a : Aᴹ is Aᴹ [ idᴹ ]Tᴹ) → Tmᴹ Γᴹ (Bᴹ [ one tᴹ a ]Tᴹ) u →
      (e : Cᴹ is Σᴹ Aᴹ Bᴹ s) → Tmᴹ Γᴹ Cᴹ (pair t u (fstω e))
    part₁ᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ (Γᴹ ▷ᴹ Aᴹ) j B} {s : k ≡ larger i j} → Tmᴹ Γᴹ Cᴹ t → (e : Cᴹ is Σᴹ Aᴹ Bᴹ s) (d : Dᴹ is Aᴹ) → Tmᴹ Γᴹ Dᴹ (part₁ t (fstω e) (fstω d))
    part₂ᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ (Γᴹ ▷ᴹ Aᴹ) j B} {s : k ≡ larger i j} (tᴹ : Tmᴹ Γᴹ Cᴹ t) (e : Cᴹ is Σᴹ Aᴹ Bᴹ s) (a : Aᴹ is Aᴹ [ idᴹ ]Tᴹ)
      (d : Dᴹ is Bᴹ [ one (part₁ᴹ tᴹ e refl) a ]Tᴹ) → Tmᴹ Γᴹ Dᴹ (part₂ t (fstω e) (fstω d))
    Σ[]ᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ (Γᴹ ▷ᴹ Aᴹ) j B} {s : k ≡ larger i j} {σᴹ : Subᴹ Δᴹ Γᴹ σ} (l : Lifts Aᴹ σᴹ) →
      Σᴹ Aᴹ Bᴹ s [ σᴹ ]Tᴹ ≡ω Σᴹ (Aᴹ [ σᴹ ]Tᴹ) (Bᴹ [ up Aᴹ σᴹ l ]Tᴹ) s
    pair[]ᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ (Γᴹ ▷ᴹ Aᴹ) j B} {s : k ≡ larger i j} {tᴹ : Tmᴹ Γᴹ Aᴹ t} {Cᴹ : Tyᴹ Γᴹ k C} {Xᴹ : Tyᴹ Δᴹ k X} {σᴹ : Subᴹ Δᴹ Γᴹ σ}
      (l : Lifts Aᴹ σᴹ) (a : Aᴹ is Aᴹ [ idᴹ ]Tᴹ) {uᴹ : Tmᴹ Γᴹ (Bᴹ [ one tᴹ a ]Tᴹ) u} (e : Cᴹ is Σᴹ Aᴹ Bᴹ s) (e' : Xᴹ is Cᴹ [ σᴹ ]Tᴹ)
      (b : Aᴹ [ σᴹ ]Tᴹ is Aᴹ [ σᴹ ]Tᴹ [ idᴹ ]Tᴹ) (g : Bᴹ [ up Aᴹ σᴹ l ]Tᴹ [ one (tᴹ [ σᴹ ]ᴹ refl) b ]Tᴹ is Bᴹ [ one tᴹ a ]Tᴹ [ σᴹ ]Tᴹ)
      (e'' : Xᴹ is Σᴹ (Aᴹ [ σᴹ ]Tᴹ) (Bᴹ [ up Aᴹ σᴹ l ]Tᴹ) s) →
      pairᴹ {Bᴹ = Bᴹ} tᴹ a uᴹ e [ σᴹ ]ᴹ e' ≡ω pairᴹ {Bᴹ = Bᴹ [ up Aᴹ σᴹ l ]Tᴹ} (tᴹ [ σᴹ ]ᴹ refl) b (uᴹ [ σᴹ ]ᴹ g) e''
    part₁[]ᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ (Γᴹ ▷ᴹ Aᴹ) j B} {s : k ≡ larger i j} {Cᴹ : Tyᴹ Γᴹ k C} {tᴹ : Tmᴹ Γᴹ Cᴹ t} {Dᴹ : Tyᴹ Γᴹ i D} {Xᴹ : Tyᴹ Δᴹ i X} {σᴹ : Subᴹ Δᴹ Γᴹ σ}
      (l : Lifts Aᴹ σᴹ) (e : Cᴹ is Σᴹ Aᴹ Bᴹ s) (d : Dᴹ is Aᴹ) (e' : Xᴹ is Dᴹ [ σᴹ ]Tᴹ) (f : Cᴹ [ σᴹ ]Tᴹ is Σᴹ (Aᴹ [ σᴹ ]Tᴹ) (Bᴹ [ up Aᴹ σᴹ l ]Tᴹ) s)
      (d' : Xᴹ is Aᴹ [ σᴹ ]Tᴹ) → part₁ᴹ {Aᴹ = Aᴹ} {Bᴹ} tᴹ e d [ σᴹ ]ᴹ e' ≡ω part₁ᴹ {Bᴹ = Bᴹ [ up Aᴹ σᴹ l ]Tᴹ} (tᴹ [ σᴹ ]ᴹ refl) f d'
    part₂[]ᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ (Γᴹ ▷ᴹ Aᴹ) j B} {s : k ≡ larger i j} {Cᴹ : Tyᴹ Γᴹ k C} {tᴹ : Tmᴹ Γᴹ Cᴹ t} {Dᴹ : Tyᴹ Γᴹ j D} {Xᴹ : Tyᴹ Δᴹ j X} {σᴹ : Subᴹ Δᴹ Γᴹ σ}
      (l : Lifts Aᴹ σᴹ) (e : Cᴹ is Σᴹ Aᴹ Bᴹ s) (a : Aᴹ is Aᴹ [ idᴹ ]Tᴹ) (d : Dᴹ is Bᴹ [ one (part₁ᴹ tᴹ e refl) a ]Tᴹ) (e' : Xᴹ is Dᴹ [ σᴹ ]Tᴹ)
      (f : Cᴹ [ σᴹ ]Tᴹ is Σᴹ (Aᴹ [ σᴹ ]Tᴹ) (Bᴹ [ up Aᴹ σᴹ l ]Tᴹ) s) (b : Aᴹ [ σᴹ ]Tᴹ is Aᴹ [ σᴹ ]Tᴹ [ idᴹ ]Tᴹ)
      (d' : Xᴹ is Bᴹ [ up Aᴹ σᴹ l ]Tᴹ [ one (part₁ᴹ {Aᴹ = Aᴹ [ σᴹ ]Tᴹ} {Bᴹ [ up Aᴹ σᴹ l ]Tᴹ} (tᴹ [ σᴹ ]ᴹ refl) f refl) b ]Tᴹ) →
      part₂ᴹ {Aᴹ = Aᴹ} {Bᴹ} tᴹ e a d [ σᴹ ]ᴹ e' ≡ω part₂ᴹ {Bᴹ = Bᴹ [ up Aᴹ σᴹ l ]Tᴹ} (tᴹ [ σᴹ ]ᴹ refl) f b d'
    part₁-pairᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ (Γᴹ ▷ᴹ Aᴹ) j B} {s : k ≡ larger i j} {Cᴹ : Tyᴹ Γᴹ k C} {Dᴹ : Tyᴹ Γᴹ i D} {tᴹ : Tmᴹ Γᴹ Aᴹ t} (a : Aᴹ is Aᴹ [ idᴹ ]Tᴹ)
      {uᴹ : Tmᴹ Γᴹ (Bᴹ [ one tᴹ a ]Tᴹ) u} (e e' : Cᴹ is Σᴹ Aᴹ Bᴹ s) (d : Dᴹ is Aᴹ) (d' : Dᴹ is Aᴹ [ idᴹ ]Tᴹ) →
      part₁ᴹ {Bᴹ = Bᴹ} (pairᴹ {Bᴹ = Bᴹ} tᴹ a uᴹ e) e' d ≡ω tᴹ [ idᴹ ]ᴹ d'
    part₂-pairᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ (Γᴹ ▷ᴹ Aᴹ) j B} {s : k ≡ larger i j} {Cᴹ : Tyᴹ Γᴹ k C} {Dᴹ : Tyᴹ Γᴹ j D} {tᴹ : Tmᴹ Γᴹ Aᴹ t} (a a' : Aᴹ is Aᴹ [ idᴹ ]Tᴹ)
      {uᴹ : Tmᴹ Γᴹ (Bᴹ [ one tᴹ a ]Tᴹ) u} (e e' : Cᴹ is Σᴹ Aᴹ Bᴹ s) (d : Dᴹ is Bᴹ [ one (part₁ᴹ {Bᴹ = Bᴹ} (pairᴹ {Bᴹ = Bᴹ} tᴹ a uᴹ e) e' refl) a' ]Tᴹ)
      (d' : Dᴹ is Bᴹ [ one tᴹ a ]Tᴹ [ idᴹ ]Tᴹ) → part₂ᴹ {Bᴹ = Bᴹ} (pairᴹ {Bᴹ = Bᴹ} tᴹ a uᴹ e) e' a' d ≡ω uᴹ [ idᴹ ]ᴹ d'
    pair-partsᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ (Γᴹ ▷ᴹ Aᴹ) j B} {s : k ≡ larger i j} {t : Tm Γ (Σ A B s)} {tᴹ : Tmᴹ Γᴹ (Σᴹ Aᴹ Bᴹ s) t} (a : Aᴹ is Aᴹ [ idᴹ ]Tᴹ) →
      _≡ω_ {A = Σω (Tm Γ (Σ A B s)) (Tmᴹ Γᴹ (Σᴹ Aᴹ Bᴹ s))} (pair {s = s} (part₁ t refl refl) (part₂ t refl refl) refl , pairᴹ {Bᴹ = Bᴹ} (part₁ᴹ tᴹ refl refl) a (part₂ᴹ tᴹ refl a refl) refl) (t , tᴹ)
