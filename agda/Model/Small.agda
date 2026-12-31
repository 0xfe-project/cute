open import Model.Sorts
import Model.Substitutions as V
import Model.Contexts as W

module Model.Small (S : Sorts) (K : V.Substitutions S) (L : W.Contexts S K) where

open import Equality
open import Syntax.Contexts
open import Syntax.Small
open Sorts S
open V S
open Substitutions K
open W S K
open Contexts L
open import Model.Lifting S K L

record Pairs : Setω₁ where
-- The empty type and the type with one element
record Small : Setω₁ where
  field
    Emptyᴹ : Tyᴹ Γᴹ zero Empty
    Empty[]ᴹ : {σᴹ : Subᴹ Δᴹ Γᴹ σ} → Emptyᴹ [ σᴹ ]Tᴹ ≡ω Emptyᴹ
    no-caseᴹ : {P : Ty (Γ ▷ Empty) j} {u : Tm Γ Empty} {D : Ty Γ j} {Dᴹ : Tyᴹ Γᴹ j D} (Pᴹ : Tyᴹ (Γᴹ ▷ᴹ Emptyᴹ) j P) (uᴹ : Tmᴹ Γᴹ Emptyᴹ u) (h : Emptyᴹ is Emptyᴹ [ idᴹ ]Tᴹ) (d : Dᴹ is Pᴹ [ one uᴹ h ]Tᴹ) →
      Tmᴹ Γᴹ Dᴹ (no-case P u (fstω d))
    no-case[]ᴹ : {Γ Δ : Con} {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {σ : Sub Δ Γ} {P : Ty (Γ ▷ Empty) j} {u : Tm Γ Empty} {D : Ty Γ j} {X : Ty Δ j} {Dᴹ : Tyᴹ Γᴹ j D} {Xᴹ : Tyᴹ Δᴹ j X} {σᴹ : Subᴹ Δᴹ Γᴹ σ} {Pᴹ : Tyᴹ (Γᴹ ▷ᴹ Emptyᴹ) j P} {uᴹ : Tmᴹ Γᴹ Emptyᴹ u}
      (h : Emptyᴹ is Emptyᴹ [ idᴹ ]Tᴹ) (d : Dᴹ is Pᴹ [ one uᴹ h ]Tᴹ) (e : Xᴹ is Dᴹ [ σᴹ ]Tᴹ) (a : Emptyᴹ is Emptyᴹ [ pᴹ ]Tᴹ) (f : Emptyᴹ is Emptyᴹ [ σᴹ ∘ᴹ pᴹ ]Tᴹ) (k : Emptyᴹ is Emptyᴹ [ σᴹ ]Tᴹ) (h' : Emptyᴹ is Emptyᴹ [ idᴹ ]Tᴹ) →
      let P' = Pᴹ [ (σᴹ ∘ᴹ pᴹ) ,ᴹ qᴹ a [ f ] ]Tᴹ in (d' : Xᴹ is P' [ one (uᴹ [ σᴹ ]ᴹ k) h' ]Tᴹ) → no-caseᴹ Pᴹ uᴹ h d [ σᴹ ]ᴹ e ≡ω no-caseᴹ P' (uᴹ [ σᴹ ]ᴹ k) h' d'
    Unitᴹ : Tyᴹ Γᴹ zero Unit
    Unit[]ᴹ : {σᴹ : Subᴹ Δᴹ Γᴹ σ} → Unitᴹ [ σᴹ ]Tᴹ ≡ω Unitᴹ
    unitᴹ : {X : Ty Γ zero} {Xᴹ : Tyᴹ Γᴹ zero X} (e : Xᴹ is Unitᴹ) → Tmᴹ Γᴹ Xᴹ (unit (fstω e))
    unit[]ᴹ : {X : Ty Γ zero} {Y : Ty Δ zero} {Xᴹ : Tyᴹ Γᴹ zero X} {Yᴹ : Tyᴹ Δᴹ zero Y} {σᴹ : Subᴹ Δᴹ Γᴹ σ} (e : Xᴹ is Unitᴹ) (e' : Yᴹ is Xᴹ [ σᴹ ]Tᴹ) (e'' : Yᴹ is Unitᴹ) → unitᴹ e [ σᴹ ]ᴹ e' ≡ω unitᴹ e''
    one-caseᴹ : {P : Ty (Γ ▷ Unit) j} {t : Tm Γ (P [ ⟨ unit refl ⟩ ]T)} {u : Tm Γ Unit} {D : Ty Γ j} {Dᴹ : Tyᴹ Γᴹ j D} (Pᴹ : Tyᴹ (Γᴹ ▷ᴹ Unitᴹ) j P) (h : Unitᴹ is Unitᴹ [ idᴹ ]Tᴹ) →
      Tmᴹ Γᴹ (Pᴹ [ one (unitᴹ refl) h ]Tᴹ) t → (uᴹ : Tmᴹ Γᴹ Unitᴹ u) (d : Dᴹ is Pᴹ [ one uᴹ h ]Tᴹ) → Tmᴹ Γᴹ Dᴹ (one-case P t u (fstω d))
    one-case[]ᴹ : {Γ Δ : Con} {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {σ : Sub Δ Γ} {P : Ty (Γ ▷ Unit) j} {t : Tm Γ (P [ ⟨ unit refl ⟩ ]T)} {u : Tm Γ Unit} {D : Ty Γ j} {X : Ty Δ j} {Dᴹ : Tyᴹ Γᴹ j D} {Xᴹ : Tyᴹ Δᴹ j X} {σᴹ : Subᴹ Δᴹ Γᴹ σ}
      {Pᴹ : Tyᴹ (Γᴹ ▷ᴹ Unitᴹ) j P} (h : Unitᴹ is Unitᴹ [ idᴹ ]Tᴹ) {tᴹ : Tmᴹ Γᴹ (Pᴹ [ one (unitᴹ refl) h ]Tᴹ) t} {uᴹ : Tmᴹ Γᴹ Unitᴹ u}
      (d : Dᴹ is Pᴹ [ one uᴹ h ]Tᴹ) (e : Xᴹ is Dᴹ [ σᴹ ]Tᴹ) (a : Unitᴹ is Unitᴹ [ pᴹ ]Tᴹ) (f : Unitᴹ is Unitᴹ [ σᴹ ∘ᴹ pᴹ ]Tᴹ) (k : Unitᴹ is Unitᴹ [ σᴹ ]Tᴹ) (h' : Unitᴹ is Unitᴹ [ idᴹ ]Tᴹ) →
      let P' = Pᴹ [ (σᴹ ∘ᴹ pᴹ) ,ᴹ qᴹ a [ f ] ]Tᴹ in (v : P' [ one (unitᴹ refl) h' ]Tᴹ is Pᴹ [ one (unitᴹ refl) h ]Tᴹ [ σᴹ ]Tᴹ) (d' : Xᴹ is P' [ one (uᴹ [ σᴹ ]ᴹ k) h' ]Tᴹ) →
      one-caseᴹ Pᴹ h tᴹ uᴹ d [ σᴹ ]ᴹ e ≡ω one-caseᴹ P' h' (tᴹ [ σᴹ ]ᴹ v) (uᴹ [ σᴹ ]ᴹ k) d'
    one-case-unitᴹ : {P : Ty (Γ ▷ Unit) j} {t : Tm Γ (P [ ⟨ unit refl ⟩ ]T)} {D : Ty Γ j} {Dᴹ : Tyᴹ Γᴹ j D} {Pᴹ : Tyᴹ (Γᴹ ▷ᴹ Unitᴹ) j P} (h : Unitᴹ is Unitᴹ [ idᴹ ]Tᴹ) {tᴹ : Tmᴹ Γᴹ (Pᴹ [ one (unitᴹ refl) h ]Tᴹ) t}
      (e : Unitᴹ is Unitᴹ) (d : Dᴹ is Pᴹ [ one (unitᴹ e) h ]Tᴹ) (d' : Dᴹ is Pᴹ [ one (unitᴹ refl) h ]Tᴹ [ idᴹ ]Tᴹ) → one-caseᴹ Pᴹ h tᴹ (unitᴹ e) d ≡ω tᴹ [ idᴹ ]ᴹ d'
