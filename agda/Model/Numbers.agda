open import Model.Sorts
import Model.Substitutions as V
import Model.Contexts as W

module Model.Numbers (S : Sorts) (K : V.Substitutions S) (L : W.Contexts S K) where

open import Equality
open import Syntax.Contexts
open import Syntax.Numbers
open Sorts S
open V S
open Substitutions K
open W S K
open Contexts L
open import Model.Lifting S K L

record Numbers : Setω₁ where
  field
    ℕᴹ : Tyᴹ Γᴹ zero ℕ
    zeᴹ : (e : Xᴹ is ℕᴹ {Γᴹ = Γᴹ}) → Tmᴹ Γᴹ Xᴹ (ze (fstω e))
    suᴹ : Tmᴹ Γᴹ ℕᴹ n → (e : Xᴹ is ℕᴹ {Γᴹ = Γᴹ}) → Tmᴹ Γᴹ Xᴹ (su n (fstω e))
    ℕ[]ᴹ : ℕᴹ [ σᴹ ]Tᴹ ≡ω ℕᴹ
    ze[]ᴹ : {Xᴹ : Tyᴹ Γᴹ zero X} {Yᴹ : Tyᴹ Δᴹ zero Y} {σᴹ : Subᴹ Δᴹ Γᴹ σ} (e : Xᴹ is ℕᴹ) (e' : Yᴹ is Xᴹ [ σᴹ ]Tᴹ)
      (e'' : Yᴹ is ℕᴹ) → zeᴹ e [ σᴹ ]ᴹ e' ≡ω zeᴹ e''
    su[]ᴹ : {nᴹ : Tmᴹ Γᴹ ℕᴹ n} {Xᴹ : Tyᴹ Γᴹ zero X} {Yᴹ : Tyᴹ Δᴹ zero Y} {σᴹ : Subᴹ Δᴹ Γᴹ σ} (e : Xᴹ is ℕᴹ)
      (e' : Yᴹ is Xᴹ [ σᴹ ]Tᴹ) (f : ℕᴹ is ℕᴹ [ σᴹ ]Tᴹ) (e'' : Yᴹ is ℕᴹ) →
      suᴹ nᴹ e [ σᴹ ]ᴹ e' ≡ω suᴹ (nᴹ [ σᴹ ]ᴹ f) e''

  nextᴹ : {Pᴹ : Tyᴹ (Γᴹ ▷ᴹ ℕᴹ) i A} → ℕᴹ is ℕᴹ [ pᴹ ]Tᴹ → ℕᴹ is ℕᴹ [ pᴹ {Aᴹ = Pᴹ} ]Tᴹ → ℕᴹ is ℕᴹ [ pᴹ ∘ᴹ pᴹ ]Tᴹ →
    Subᴹ (Γᴹ ▷ᴹ ℕᴹ ▷ᴹ Pᴹ) (Γᴹ ▷ᴹ ℕᴹ) (next {A = A})
  nextᴹ a b c = (pᴹ ∘ᴹ pᴹ) ,ᴹ suᴹ (qᴹ a [ pᴹ ]ᴹ b) refl [ c ]

  field
    recᴹ : (Pᴹ : Tyᴹ (Γᴹ ▷ᴹ ℕᴹ) i A) (h : ℕᴹ is ℕᴹ [ idᴹ ]Tᴹ) (a : ℕᴹ is ℕᴹ [ pᴹ ]Tᴹ) (b : ℕᴹ is ℕᴹ [ pᴹ {Aᴹ = Pᴹ} ]Tᴹ)
      (c : ℕᴹ is ℕᴹ [ pᴹ ∘ᴹ pᴹ ]Tᴹ) →
      Tmᴹ Γᴹ (Pᴹ [ one (zeᴹ refl) h ]Tᴹ) z → Tmᴹ (Γᴹ ▷ᴹ ℕᴹ ▷ᴹ Pᴹ) (Pᴹ [ nextᴹ a b c ]Tᴹ) t → (nᴹ : Tmᴹ Γᴹ ℕᴹ n) →
      (d : Dᴹ is Pᴹ [ one nᴹ h ]Tᴹ) → Tmᴹ Γᴹ Dᴹ (rec A z t n (fstω d))
    reczeᴹ : {Pᴹ : Tyᴹ (Γᴹ ▷ᴹ ℕᴹ) i A} {Dᴹ : Tyᴹ Γᴹ i D} (h : ℕᴹ is ℕᴹ [ idᴹ ]Tᴹ) (a : ℕᴹ is ℕᴹ [ pᴹ ]Tᴹ)
      (b : ℕᴹ is ℕᴹ [ pᴹ {Aᴹ = Pᴹ} ]Tᴹ) (c : ℕᴹ is ℕᴹ [ pᴹ ∘ᴹ pᴹ ]Tᴹ) {zᴹ : Tmᴹ Γᴹ (Pᴹ [ one (zeᴹ refl) h ]Tᴹ) z}
      {tᴹ : Tmᴹ (Γᴹ ▷ᴹ ℕᴹ ▷ᴹ Pᴹ) (Pᴹ [ nextᴹ a b c ]Tᴹ) t} (e : ℕᴹ is ℕᴹ) (d : Dᴹ is Pᴹ [ one (zeᴹ e) h ]Tᴹ)
      (d' : Dᴹ is Pᴹ [ one (zeᴹ refl) h ]Tᴹ [ idᴹ ]Tᴹ) →
      recᴹ Pᴹ h a b c zᴹ tᴹ (zeᴹ e) d ≡ω zᴹ [ idᴹ ]ᴹ d'
    recsuᴹ : {Pᴹ : Tyᴹ (Γᴹ ▷ᴹ ℕᴹ) i A} {Dᴹ : Tyᴹ Γᴹ i D} (h : ℕᴹ is ℕᴹ [ idᴹ ]Tᴹ) (a : ℕᴹ is ℕᴹ [ pᴹ ]Tᴹ)
      (b : ℕᴹ is ℕᴹ [ pᴹ {Aᴹ = Pᴹ} ]Tᴹ) (c : ℕᴹ is ℕᴹ [ pᴹ ∘ᴹ pᴹ ]Tᴹ) {zᴹ : Tmᴹ Γᴹ (Pᴹ [ one (zeᴹ refl) h ]Tᴹ) z}
      {tᴹ : Tmᴹ (Γᴹ ▷ᴹ ℕᴹ ▷ᴹ Pᴹ) (Pᴹ [ nextᴹ a b c ]Tᴹ) t} {nᴹ : Tmᴹ Γᴹ ℕᴹ n} (e : ℕᴹ is ℕᴹ)
      (d : Dᴹ is Pᴹ [ one (suᴹ nᴹ e) h ]Tᴹ)
      (d' : Dᴹ is Pᴹ [ nextᴹ a b c ]Tᴹ [ _,ᴹ_[_] {Aᴹ = Pᴹ} (one nᴹ h) (recᴹ Pᴹ h a b c zᴹ tᴹ nᴹ refl) refl ]Tᴹ) →
      recᴹ Pᴹ h a b c zᴹ tᴹ (suᴹ nᴹ e) d ≡ω tᴹ [ _,ᴹ_[_] {Aᴹ = Pᴹ} (one nᴹ h) (recᴹ Pᴹ h a b c zᴹ tᴹ nᴹ refl) refl ]ᴹ d'
    rec[]ᴹ : {Γ Δ : Con} {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {σ : Sub Δ Γ} {A : Ty (Γ ▷ ℕ) i} {D : Ty Γ i} {X : Ty Δ i} {n : Tm Γ ℕ}
      {z : Tm Γ (A [ ⟨ ze refl ⟩ ]T)} {t : Tm (Γ ▷ ℕ ▷ A) (A [ next ]T)}
      {Pᴹ : Tyᴹ (Γᴹ ▷ᴹ ℕᴹ) i A} {Dᴹ : Tyᴹ Γᴹ i D} {Xᴹ : Tyᴹ Δᴹ i X} {σᴹ : Subᴹ Δᴹ Γᴹ σ}
      (h : ℕᴹ is ℕᴹ [ idᴹ ]Tᴹ) (a : ℕᴹ is ℕᴹ [ pᴹ ]Tᴹ)
      (b : ℕᴹ is ℕᴹ [ pᴹ {Aᴹ = Pᴹ} ]Tᴹ) (c : ℕᴹ is ℕᴹ [ pᴹ ∘ᴹ pᴹ ]Tᴹ) {zᴹ : Tmᴹ Γᴹ (Pᴹ [ one (zeᴹ refl) h ]Tᴹ) z}
      {tᴹ : Tmᴹ (Γᴹ ▷ᴹ ℕᴹ ▷ᴹ Pᴹ) (Pᴹ [ nextᴹ a b c ]Tᴹ) t} {nᴹ : Tmᴹ Γᴹ ℕᴹ n}
      (d : Dᴹ is Pᴹ [ one nᴹ h ]Tᴹ) (e : Xᴹ is Dᴹ [ σᴹ ]Tᴹ)
      (a' : ℕᴹ is ℕᴹ [ pᴹ ]Tᴹ) (k : ℕᴹ is ℕᴹ [ σᴹ ∘ᴹ pᴹ ]Tᴹ) (m : ℕᴹ is ℕᴹ [ σᴹ ]Tᴹ) →
      let σ↑ = (σᴹ ∘ᴹ pᴹ) ,ᴹ qᴹ a' [ k ]
          P' = Pᴹ [ σ↑ ]Tᴹ in
      (h' : ℕᴹ is ℕᴹ [ idᴹ ]Tᴹ) (b' : ℕᴹ is ℕᴹ [ pᴹ {Aᴹ = P'} ]Tᴹ) (c' : ℕᴹ is ℕᴹ [ pᴹ ∘ᴹ pᴹ ]Tᴹ)
      (v : P' [ one (zeᴹ refl) h' ]Tᴹ is Pᴹ [ one (zeᴹ refl) h ]Tᴹ [ σᴹ ]Tᴹ) (l : Lifts Pᴹ σ↑)
      (w : P' [ nextᴹ a' b' c' ]Tᴹ is Pᴹ [ nextᴹ a b c ]Tᴹ [ up Pᴹ σ↑ l ]Tᴹ)
      (d' : Xᴹ is P' [ one (nᴹ [ σᴹ ]ᴹ m) h' ]Tᴹ) →
      recᴹ Pᴹ h a b c zᴹ tᴹ nᴹ d [ σᴹ ]ᴹ e ≡ω
        recᴹ P' h' a' b' c' (zᴹ [ σᴹ ]ᴹ v) (tᴹ [ up Pᴹ σ↑ l ]ᴹ w) (nᴹ [ σᴹ ]ᴹ m) d'
