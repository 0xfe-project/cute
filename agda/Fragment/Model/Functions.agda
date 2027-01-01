open import Fragment.Model.Sorts
import Fragment.Model.Substitutions as V
import Fragment.Model.Contexts as W

module Fragment.Model.Functions (S : Sorts) (K : V.Substitutions S) (L : W.Contexts S K) where

open import Equality
open import Fragment.Contexts
open import Fragment.Functions
open import Terms.Larger
open Sorts S
open V S
open Substitutions K
open W S K
open Contexts L
open import Fragment.Model.Lifting S K L

private variable
  k : Nat

record Functions : Setω₁ where
  field
    Πᴹ : (Aᴹ : Tyᴹ Γᴹ i A) → Tyᴹ (Γᴹ ▷ᴹ Aᴹ) j B → (s : k ≡ larger i j) → Tyᴹ Γᴹ k (Π A B s)
    lamᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ (Γᴹ ▷ᴹ Aᴹ) j B} {s : k ≡ larger i j} → Tmᴹ (Γᴹ ▷ᴹ Aᴹ) Bᴹ t → (e : Cᴹ is Πᴹ Aᴹ Bᴹ s) → Tmᴹ Γᴹ Cᴹ (lam t (fstω e))
    appᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ (Γᴹ ▷ᴹ Aᴹ) j B} {s : k ≡ larger i j} → Tmᴹ Γᴹ Cᴹ t → (e : Cᴹ is Πᴹ Aᴹ Bᴹ s) (uᴹ : Tmᴹ Γᴹ Aᴹ u)
      (a : Aᴹ is Aᴹ [ idᴹ ]Tᴹ) (d : Dᴹ is Bᴹ [ one uᴹ a ]Tᴹ) → Tmᴹ Γᴹ Dᴹ (app t (fstω e) u (fstω d))
    Π[]ᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ (Γᴹ ▷ᴹ Aᴹ) j B} {s : k ≡ larger i j} {σᴹ : Subᴹ Δᴹ Γᴹ σ} (l : Lifts Aᴹ σᴹ) →
      Πᴹ Aᴹ Bᴹ s [ σᴹ ]Tᴹ ≡ω Πᴹ (Aᴹ [ σᴹ ]Tᴹ) (Bᴹ [ up Aᴹ σᴹ l ]Tᴹ) s
    lam[]ᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ (Γᴹ ▷ᴹ Aᴹ) j B} {s : k ≡ larger i j} {tᴹ : Tmᴹ (Γᴹ ▷ᴹ Aᴹ) Bᴹ t} {Cᴹ : Tyᴹ Γᴹ k C} {Xᴹ : Tyᴹ Δᴹ k X}
      {σᴹ : Subᴹ Δᴹ Γᴹ σ} (l : Lifts Aᴹ σᴹ) (e : Cᴹ is Πᴹ Aᴹ Bᴹ s) (e' : Xᴹ is Cᴹ [ σᴹ ]Tᴹ)
      (e'' : Xᴹ is Πᴹ (Aᴹ [ σᴹ ]Tᴹ) (Bᴹ [ up Aᴹ σᴹ l ]Tᴹ) s) →
      lamᴹ tᴹ e [ σᴹ ]ᴹ e' ≡ω lamᴹ (tᴹ [ up Aᴹ σᴹ l ]ᴹ refl) e''
    app[]ᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ (Γᴹ ▷ᴹ Aᴹ) j B} {s : k ≡ larger i j} {Cᴹ : Tyᴹ Γᴹ k C} {Dᴹ : Tyᴹ Γᴹ j D} {Xᴹ : Tyᴹ Δᴹ j X}
      {tᴹ : Tmᴹ Γᴹ Cᴹ t} {uᴹ : Tmᴹ Γᴹ Aᴹ u} {σᴹ : Subᴹ Δᴹ Γᴹ σ} (l : Lifts Aᴹ σᴹ)
      (e : Cᴹ is Πᴹ Aᴹ Bᴹ s) (a : Aᴹ is Aᴹ [ idᴹ ]Tᴹ) (d : Dᴹ is Bᴹ [ one uᴹ a ]Tᴹ) (e' : Xᴹ is Dᴹ [ σᴹ ]Tᴹ)
      (f : Cᴹ [ σᴹ ]Tᴹ is Πᴹ (Aᴹ [ σᴹ ]Tᴹ) (Bᴹ [ up Aᴹ σᴹ l ]Tᴹ) s) (b : Aᴹ [ σᴹ ]Tᴹ is Aᴹ [ σᴹ ]Tᴹ [ idᴹ ]Tᴹ)
      (g : Xᴹ is Bᴹ [ up Aᴹ σᴹ l ]Tᴹ [ one (uᴹ [ σᴹ ]ᴹ refl) b ]Tᴹ) →
      appᴹ tᴹ e uᴹ a d [ σᴹ ]ᴹ e' ≡ω appᴹ (tᴹ [ σᴹ ]ᴹ refl) f (uᴹ [ σᴹ ]ᴹ refl) b g
    Πβᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ (Γᴹ ▷ᴹ Aᴹ) j B} {s : k ≡ larger i j} {Cᴹ : Tyᴹ Γᴹ k C} {Dᴹ : Tyᴹ Γᴹ j D}
      {tᴹ : Tmᴹ (Γᴹ ▷ᴹ Aᴹ) Bᴹ t} {uᴹ : Tmᴹ Γᴹ Aᴹ u} (e e' : Cᴹ is Πᴹ Aᴹ Bᴹ s) (a : Aᴹ is Aᴹ [ idᴹ ]Tᴹ)
      (d : Dᴹ is Bᴹ [ one uᴹ a ]Tᴹ) →
      appᴹ (lamᴹ tᴹ e) e' uᴹ a d ≡ω tᴹ [ one uᴹ a ]ᴹ d
    Πηᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ (Γᴹ ▷ᴹ Aᴹ) j B} {s : k ≡ larger i j} {t : Tm Γ (Π A B s)} {tᴹ : Tmᴹ Γᴹ (Πᴹ Aᴹ Bᴹ s) t} (l : Lifts Aᴹ pᴹ)
      (e : Πᴹ Aᴹ Bᴹ s [ pᴹ ]Tᴹ is Πᴹ (Aᴹ [ pᴹ ]Tᴹ) (Bᴹ [ up Aᴹ pᴹ l ]Tᴹ) s) (a : Aᴹ [ pᴹ ]Tᴹ is Aᴹ [ pᴹ ]Tᴹ [ idᴹ ]Tᴹ)
      (d : Bᴹ is Bᴹ [ up Aᴹ pᴹ l ]Tᴹ [ one (qᴹ refl) a ]Tᴹ) →
      _≡ω_ {A = Σω (Tm Γ (Π A B s)) (Tmᴹ Γᴹ (Πᴹ Aᴹ Bᴹ s))}
        (lam {s = s} (app (t [ p ] refl) refl (q refl) refl) refl , lamᴹ (appᴹ (tᴹ [ pᴹ ]ᴹ refl) e (qᴹ refl) a d) refl) (t , tᴹ)
