open import Model.Sorts
import Model.Substitutions as V
import Model.Contexts as W

module Model.Sums (S : Sorts) (K : V.Substitutions S) (L : W.Contexts S K) where

open import Equality
open import Syntax.Contexts
open import Syntax.Sums
open Sorts S
open V S
open Substitutions K
open W S K
open Contexts L
open import Model.Lifting S K L

record Pairs : Setω₁ where
record Sums : Setω₁ where
  field
    Sumᴹ : Tyᴹ Γᴹ i A → Tyᴹ Γᴹ i B → Tyᴹ Γᴹ i (Sum A B)
    inlᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ Γᴹ i B} → Tmᴹ Γᴹ Aᴹ t → (e : Cᴹ is Sumᴹ Aᴹ Bᴹ) → Tmᴹ Γᴹ Cᴹ (inl t (fstω e))
    inrᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ Γᴹ i B} → Tmᴹ Γᴹ Bᴹ t → (e : Cᴹ is Sumᴹ Aᴹ Bᴹ) → Tmᴹ Γᴹ Cᴹ (inr t (fstω e))
    Sum[]ᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ Γᴹ i B} {σᴹ : Subᴹ Δᴹ Γᴹ σ} → Sumᴹ Aᴹ Bᴹ [ σᴹ ]Tᴹ ≡ω Sumᴹ (Aᴹ [ σᴹ ]Tᴹ) (Bᴹ [ σᴹ ]Tᴹ)
    inl[]ᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ Γᴹ i B} {Cᴹ : Tyᴹ Γᴹ i C} {tᴹ : Tmᴹ Γᴹ Aᴹ t} {Xᴹ : Tyᴹ Δᴹ i X} {σᴹ : Subᴹ Δᴹ Γᴹ σ}
      (e : Cᴹ is Sumᴹ Aᴹ Bᴹ) (e' : Xᴹ is Cᴹ [ σᴹ ]Tᴹ) (e'' : Xᴹ is Sumᴹ (Aᴹ [ σᴹ ]Tᴹ) (Bᴹ [ σᴹ ]Tᴹ)) →
      inlᴹ {Aᴹ = Aᴹ} {Bᴹ} tᴹ e [ σᴹ ]ᴹ e' ≡ω inlᴹ {Aᴹ = Aᴹ [ σᴹ ]Tᴹ} {Bᴹ [ σᴹ ]Tᴹ} (tᴹ [ σᴹ ]ᴹ refl) e''
    inr[]ᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ Γᴹ i B} {Cᴹ : Tyᴹ Γᴹ i C} {tᴹ : Tmᴹ Γᴹ Bᴹ t} {Xᴹ : Tyᴹ Δᴹ i X} {σᴹ : Subᴹ Δᴹ Γᴹ σ}
      (e : Cᴹ is Sumᴹ Aᴹ Bᴹ) (e' : Xᴹ is Cᴹ [ σᴹ ]Tᴹ) (e'' : Xᴹ is Sumᴹ (Aᴹ [ σᴹ ]Tᴹ) (Bᴹ [ σᴹ ]Tᴹ)) →
      inrᴹ {Aᴹ = Aᴹ} {Bᴹ} tᴹ e [ σᴹ ]ᴹ e' ≡ω inrᴹ {Aᴹ = Aᴹ [ σᴹ ]Tᴹ} {Bᴹ [ σᴹ ]Tᴹ} (tᴹ [ σᴹ ]ᴹ refl) e''

  Weaker : (Aᴹ : Tyᴹ Γᴹ i A) (Bᴹ : Tyᴹ Γᴹ i B) {D : Ty Γ i} (Dᴹ : Tyᴹ Γᴹ i D) → Prop
  Weaker Aᴹ Bᴹ Dᴹ = Sumᴹ (Aᴹ [ pᴹ {Aᴹ = Dᴹ} ]Tᴹ) (Bᴹ [ pᴹ {Aᴹ = Dᴹ} ]Tᴹ) is Sumᴹ Aᴹ Bᴹ [ pᴹ {Aᴹ = Dᴹ} ]Tᴹ

  to-inlᴹ : (Aᴹ : Tyᴹ Γᴹ i A) (Bᴹ : Tyᴹ Γᴹ i B) → Weaker Aᴹ Bᴹ Aᴹ → Subᴹ (Γᴹ ▷ᴹ Aᴹ) (Γᴹ ▷ᴹ Sumᴹ Aᴹ Bᴹ) to-inl
  to-inlᴹ Aᴹ Bᴹ w = pᴹ ,ᴹ inlᴹ {Aᴹ = Aᴹ [ pᴹ ]Tᴹ} {Bᴹ [ pᴹ ]Tᴹ} (qᴹ refl) refl [ w ]

  to-inrᴹ : (Aᴹ : Tyᴹ Γᴹ i A) (Bᴹ : Tyᴹ Γᴹ i B) → Weaker Aᴹ Bᴹ Bᴹ → Subᴹ (Γᴹ ▷ᴹ Bᴹ) (Γᴹ ▷ᴹ Sumᴹ Aᴹ Bᴹ) to-inr
  to-inrᴹ Aᴹ Bᴹ w = pᴹ ,ᴹ inrᴹ {Aᴹ = Aᴹ [ pᴹ ]Tᴹ} {Bᴹ [ pᴹ ]Tᴹ} (qᴹ refl) refl [ w ]

  field
    casesᴹ : {A B : Ty Γ i} {P : Ty (Γ ▷ Sum A B) j} {D : Ty Γ j} {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ Γᴹ i B} {Dᴹ : Tyᴹ Γᴹ j D} {l : Tm (Γ ▷ A) (P [ to-inl ]T)} {r : Tm (Γ ▷ B) (P [ to-inr ]T)} {u : Tm Γ (Sum A B)}
      (Pᴹ : Tyᴹ (Γᴹ ▷ᴹ Sumᴹ Aᴹ Bᴹ) j P) (v : Weaker Aᴹ Bᴹ Aᴹ) (w : Weaker Aᴹ Bᴹ Bᴹ) → Tmᴹ (Γᴹ ▷ᴹ Aᴹ) (Pᴹ [ to-inlᴹ Aᴹ Bᴹ v ]Tᴹ) l → Tmᴹ (Γᴹ ▷ᴹ Bᴹ) (Pᴹ [ to-inrᴹ Aᴹ Bᴹ w ]Tᴹ) r →
      (uᴹ : Tmᴹ Γᴹ (Sumᴹ Aᴹ Bᴹ) u) (h : Sumᴹ Aᴹ Bᴹ is Sumᴹ Aᴹ Bᴹ [ idᴹ ]Tᴹ) (d : Dᴹ is Pᴹ [ one uᴹ h ]Tᴹ) → Tmᴹ Γᴹ Dᴹ (cases P l r u (fstω d))
    cases[]ᴹ : {Γ Δ : Con} {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {σ : Sub Δ Γ} {A B : Ty Γ i} {P : Ty (Γ ▷ Sum A B) j} {D : Ty Γ j} {X : Ty Δ j} {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ Γᴹ i B} {Dᴹ : Tyᴹ Γᴹ j D} {Xᴹ : Tyᴹ Δᴹ j X}
      {l : Tm (Γ ▷ A) (P [ to-inl ]T)} {r : Tm (Γ ▷ B) (P [ to-inr ]T)} {u : Tm Γ (Sum A B)} {σᴹ : Subᴹ Δᴹ Γᴹ σ}
      {Pᴹ : Tyᴹ (Γᴹ ▷ᴹ Sumᴹ Aᴹ Bᴹ) j P} (v : Weaker Aᴹ Bᴹ Aᴹ) (w : Weaker Aᴹ Bᴹ Bᴹ) {lᴹ : Tmᴹ (Γᴹ ▷ᴹ Aᴹ) (Pᴹ [ to-inlᴹ Aᴹ Bᴹ v ]Tᴹ) l} {rᴹ : Tmᴹ (Γᴹ ▷ᴹ Bᴹ) (Pᴹ [ to-inrᴹ Aᴹ Bᴹ w ]Tᴹ) r}
      {uᴹ : Tmᴹ Γᴹ (Sumᴹ Aᴹ Bᴹ) u} (h : Sumᴹ Aᴹ Bᴹ is Sumᴹ Aᴹ Bᴹ [ idᴹ ]Tᴹ) (d : Dᴹ is Pᴹ [ one uᴹ h ]Tᴹ) (e : Xᴹ is Dᴹ [ σᴹ ]Tᴹ)
      (f : Sumᴹ (Aᴹ [ σᴹ ]Tᴹ) (Bᴹ [ σᴹ ]Tᴹ) [ pᴹ ]Tᴹ is Sumᴹ Aᴹ Bᴹ [ σᴹ ∘ᴹ pᴹ ]Tᴹ) →
      let σ↑ = (σᴹ ∘ᴹ pᴹ) ,ᴹ qᴹ refl [ f ]
          P' = Pᴹ [ σ↑ ]Tᴹ in
      (v' : Weaker (Aᴹ [ σᴹ ]Tᴹ) (Bᴹ [ σᴹ ]Tᴹ) (Aᴹ [ σᴹ ]Tᴹ)) (w' : Weaker (Aᴹ [ σᴹ ]Tᴹ) (Bᴹ [ σᴹ ]Tᴹ) (Bᴹ [ σᴹ ]Tᴹ)) (a : Lifts Aᴹ σᴹ) (b : Lifts Bᴹ σᴹ)
      (m : P' [ to-inlᴹ (Aᴹ [ σᴹ ]Tᴹ) (Bᴹ [ σᴹ ]Tᴹ) v' ]Tᴹ is Pᴹ [ to-inlᴹ Aᴹ Bᴹ v ]Tᴹ [ up Aᴹ σᴹ a ]Tᴹ)
      (n : P' [ to-inrᴹ (Aᴹ [ σᴹ ]Tᴹ) (Bᴹ [ σᴹ ]Tᴹ) w' ]Tᴹ is Pᴹ [ to-inrᴹ Aᴹ Bᴹ w ]Tᴹ [ up Bᴹ σᴹ b ]Tᴹ)
      (k : Sumᴹ (Aᴹ [ σᴹ ]Tᴹ) (Bᴹ [ σᴹ ]Tᴹ) is Sumᴹ Aᴹ Bᴹ [ σᴹ ]Tᴹ) (h' : Sumᴹ (Aᴹ [ σᴹ ]Tᴹ) (Bᴹ [ σᴹ ]Tᴹ) is Sumᴹ (Aᴹ [ σᴹ ]Tᴹ) (Bᴹ [ σᴹ ]Tᴹ) [ idᴹ ]Tᴹ)
      (d' : Xᴹ is P' [ one (uᴹ [ σᴹ ]ᴹ k) h' ]Tᴹ) →
      casesᴹ {Aᴹ = Aᴹ} {Bᴹ} Pᴹ v w lᴹ rᴹ uᴹ h d [ σᴹ ]ᴹ e ≡ω casesᴹ {Aᴹ = Aᴹ [ σᴹ ]Tᴹ} {Bᴹ [ σᴹ ]Tᴹ} P' v' w' (lᴹ [ up Aᴹ σᴹ a ]ᴹ m) (rᴹ [ up Bᴹ σᴹ b ]ᴹ n) (uᴹ [ σᴹ ]ᴹ k) h' d'
    cases-inlᴹ : {A B : Ty Γ i} {P : Ty (Γ ▷ Sum A B) j} {D : Ty Γ j} {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ Γᴹ i B} {Dᴹ : Tyᴹ Γᴹ j D} {l : Tm (Γ ▷ A) (P [ to-inl ]T)} {r : Tm (Γ ▷ B) (P [ to-inr ]T)} {t : Tm Γ A}
      {Pᴹ : Tyᴹ (Γᴹ ▷ᴹ Sumᴹ Aᴹ Bᴹ) j P} (v : Weaker Aᴹ Bᴹ Aᴹ) (w : Weaker Aᴹ Bᴹ Bᴹ) {lᴹ : Tmᴹ (Γᴹ ▷ᴹ Aᴹ) (Pᴹ [ to-inlᴹ Aᴹ Bᴹ v ]Tᴹ) l} {rᴹ : Tmᴹ (Γᴹ ▷ᴹ Bᴹ) (Pᴹ [ to-inrᴹ Aᴹ Bᴹ w ]Tᴹ) r}
      {tᴹ : Tmᴹ Γᴹ Aᴹ t} (e : Sumᴹ Aᴹ Bᴹ is Sumᴹ Aᴹ Bᴹ) (h : Sumᴹ Aᴹ Bᴹ is Sumᴹ Aᴹ Bᴹ [ idᴹ ]Tᴹ) (d : Dᴹ is Pᴹ [ one (inlᴹ tᴹ e) h ]Tᴹ) (a : Aᴹ is Aᴹ [ idᴹ ]Tᴹ)
      (d' : Dᴹ is Pᴹ [ to-inlᴹ Aᴹ Bᴹ v ]Tᴹ [ one tᴹ a ]Tᴹ) → casesᴹ {Aᴹ = Aᴹ} {Bᴹ} Pᴹ v w lᴹ rᴹ (inlᴹ tᴹ e) h d ≡ω lᴹ [ one tᴹ a ]ᴹ d'
    cases-inrᴹ : {A B : Ty Γ i} {P : Ty (Γ ▷ Sum A B) j} {D : Ty Γ j} {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ Γᴹ i B} {Dᴹ : Tyᴹ Γᴹ j D} {l : Tm (Γ ▷ A) (P [ to-inl ]T)} {r : Tm (Γ ▷ B) (P [ to-inr ]T)} {t : Tm Γ B}
      {Pᴹ : Tyᴹ (Γᴹ ▷ᴹ Sumᴹ Aᴹ Bᴹ) j P} (v : Weaker Aᴹ Bᴹ Aᴹ) (w : Weaker Aᴹ Bᴹ Bᴹ) {lᴹ : Tmᴹ (Γᴹ ▷ᴹ Aᴹ) (Pᴹ [ to-inlᴹ Aᴹ Bᴹ v ]Tᴹ) l} {rᴹ : Tmᴹ (Γᴹ ▷ᴹ Bᴹ) (Pᴹ [ to-inrᴹ Aᴹ Bᴹ w ]Tᴹ) r}
      {tᴹ : Tmᴹ Γᴹ Bᴹ t} (e : Sumᴹ Aᴹ Bᴹ is Sumᴹ Aᴹ Bᴹ) (h : Sumᴹ Aᴹ Bᴹ is Sumᴹ Aᴹ Bᴹ [ idᴹ ]Tᴹ) (d : Dᴹ is Pᴹ [ one (inrᴹ tᴹ e) h ]Tᴹ) (a : Bᴹ is Bᴹ [ idᴹ ]Tᴹ)
      (d' : Dᴹ is Pᴹ [ to-inrᴹ Aᴹ Bᴹ w ]Tᴹ [ one tᴹ a ]Tᴹ) → casesᴹ {Aᴹ = Aᴹ} {Bᴹ} Pᴹ v w lᴹ rᴹ (inrᴹ tᴹ e) h d ≡ω rᴹ [ one tᴹ a ]ᴹ d'
