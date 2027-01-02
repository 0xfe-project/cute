open import Model.Sorts
import Model.Substitutions as V
import Model.Contexts as W
import Model.Places as R
import Model.Faces as E
import Model.Numbers as N

module Model.Compositions (S : Sorts) (K : V.Substitutions S) (L : W.Contexts S K) (P : R.Places S K L) (F : E.Faces S K L P) (M : N.Numbers S K L) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Numbers
open import Syntax.Kan
open import Syntax.NumberOperations using (su-same)
open Sorts S
open V S
open Substitutions K
open W S K
open Contexts L
open import Model.Lifting S K L
open R S K L
open Places P
open E S K L P
open Faces F
open N S K L
open Numbers M

-- The face of the sides is the face r on the line.
OnLine : {Γᴹ : Conᴹ Γ} {r : Int Γ} {s : Int (Γ ▷I)} → Intᴹ Γᴹ r → Intᴹ (Γᴹ ▷Iᴹ) s → Prop
OnLine rᴹ sᴹ = sᴹ is-place rᴹ [ pIᴹ ]Iᴹ

Starts : {Γᴹ : Conᴹ Γ} {r : Int Γ} {s : Int (Γ ▷I)} → Intᴹ Γᴹ r → Intᴹ (Γᴹ ▷Iᴹ) s → Prop
Starts rᴹ sᴹ = sᴹ [ pFᴹ {rᴹ = rᴹ} ,Iᴹ startᴹ ]Iᴹ is-place finishᴹ

sides-startᴹ : {Γᴹ : Conᴹ Γ} {r : Int Γ} {s : Int (Γ ▷I)} (rᴹ : Intᴹ Γᴹ r) (sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s) {c : s ≡ r [ pI ]I} → Starts rᴹ sᴹ →
  Subᴹ (Γᴹ ▷Fᴹ rᴹ) (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) (sides-start {r = r} {s} c)
sides-startᴹ rᴹ sᴹ k = (pFᴹ ,Iᴹ startᴹ) ,Fᴹ k

Finishes : {Γᴹ : Conᴹ Γ} {s : Int (Γ ▷I)} → Intᴹ (Γᴹ ▷Iᴹ) s → Prop
Finishes sᴹ = sᴹ [ oneI finishᴹ ]Iᴹ is-place finishᴹ

sides-finishᴹ : {Γᴹ : Conᴹ Γ} {r : Int Γ} {s : Int (Γ ▷I)} (sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s) {c : s ≡ r [ pI ]I} {f : r ≡ finish} → Finishes sᴹ →
  Subᴹ Γᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) (sides-finish {r = r} {s} c f)
sides-finishᴹ sᴹ k = oneI finishᴹ ,Fᴹ k

-- The types that the sides lie in, and the type of the base on the face, go together.
Aside : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {r : Int Γ} {s : Int (Γ ▷I)} (Aᴹ : Tyᴹ Γᴹ i A) (rᴹ : Intᴹ Γᴹ r) (sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s) {c : s ≡ r [ pI ]I} → Starts rᴹ sᴹ → Prop
Aside Aᴹ rᴹ sᴹ {c} k = Aᴹ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ is Aᴹ [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ [ sides-startᴹ rᴹ sᴹ {c} k ]Tᴹ

-- The base is where the sides start.
Meets : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} (Aᴹ : Tyᴹ Γᴹ i A) {r : Int Γ} {s : Int (Γ ▷I)} (rᴹ : Intᴹ Γᴹ r) (sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s) (c : s ≡ r [ pI ]I) {u : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)} {a : Tm Γ A} →
  Tmᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) (Aᴹ [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ) u → Tmᴹ Γᴹ Aᴹ a → (k : Starts rᴹ sᴹ) → Aside Aᴹ rᴹ sᴹ {c} k → Prop
Meets {Γ = Γ} {Γᴹ = Γᴹ} {A} Aᴹ {r} rᴹ sᴹ c uᴹ aᴹ k n =
  _≡ω_ {A = Σω (Tm (Γ ▷F r) (A [ pF ]T)) (Tmᴹ (Γᴹ ▷Fᴹ rᴹ) (Aᴹ [ pFᴹ ]Tᴹ))} (_ , aᴹ [ pFᴹ ]ᴹ refl) (_ , uᴹ [ sides-startᴹ rᴹ sᴹ {c} k ]ᴹ n)

record Compositions : Setω₁ where
  field
    compᴹ : {Γᴹ : Conᴹ Γ} {A X : Ty Γ i} {r : Int Γ} {s : Int (Γ ▷I)} {u : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)} {a : Tm Γ A} {Aᴹ : Tyᴹ Γᴹ i A} {Xᴹ : Tyᴹ Γᴹ i X} {rᴹ : Intᴹ Γᴹ r} {sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s}
      (c : OnLine rᴹ sᴹ) (uᴹ : Tmᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) (Aᴹ [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ) u) (aᴹ : Tmᴹ Γᴹ Aᴹ a) (k : Starts rᴹ sᴹ) (n : Aside Aᴹ rᴹ sᴹ {fstω c} k) (b : Meets Aᴹ rᴹ sᴹ (fstω c) uᴹ aᴹ k n) (e : Xᴹ is Aᴹ) →
      Tmᴹ Γᴹ Xᴹ (comp {A = A} {r} {s} (fstω c) u a (fstω b) (fstω e))
    comp[]ᴹ : {Γ Δ : Con} {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {A X : Ty Γ i} {r : Int Γ} {s : Int (Γ ▷I)} {u : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)} {a : Tm Γ A} {Aᴹ : Tyᴹ Γᴹ i A} {Xᴹ : Tyᴹ Γᴹ i X} {rᴹ : Intᴹ Γᴹ r} {sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s}
      (c : OnLine rᴹ sᴹ) (uᴹ : Tmᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) (Aᴹ [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ) u) (aᴹ : Tmᴹ Γᴹ Aᴹ a) (k : Starts rᴹ sᴹ) (n : Aside Aᴹ rᴹ sᴹ {fstω c} k) (b : Meets Aᴹ rᴹ sᴹ (fstω c) uᴹ aᴹ k n) (e : Xᴹ is Aᴹ)
      {σ : Sub Δ Γ} {σᴹ : Subᴹ Δᴹ Γᴹ σ} {Y : Ty Δ i} {Yᴹ : Tyᴹ Δᴹ i Y} (e' : Yᴹ is Xᴹ [ σᴹ ]Tᴹ)
      (c' : OnLine (rᴹ [ σᴹ ]Iᴹ) (sᴹ [ upI σᴹ ]Iᴹ)) (l : Keeps sᴹ (upI σᴹ)) (v : Aᴹ [ σᴹ ]Tᴹ [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ is Aᴹ [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ [ upF {rᴹ = sᴹ} (upI σᴹ) l ]Tᴹ)
      (k' : Starts (rᴹ [ σᴹ ]Iᴹ) (sᴹ [ upI σᴹ ]Iᴹ)) (n' : Aside (Aᴹ [ σᴹ ]Tᴹ) (rᴹ [ σᴹ ]Iᴹ) (sᴹ [ upI σᴹ ]Iᴹ) {fstω c'} k')
      (b' : Meets (Aᴹ [ σᴹ ]Tᴹ) (rᴹ [ σᴹ ]Iᴹ) (sᴹ [ upI σᴹ ]Iᴹ) (fstω c') (uᴹ [ upF {rᴹ = sᴹ} (upI σᴹ) l ]ᴹ v) (aᴹ [ σᴹ ]ᴹ refl) k' n') (e'' : Yᴹ is Aᴹ [ σᴹ ]Tᴹ) →
      compᴹ {Aᴹ = Aᴹ} {Xᴹ} {rᴹ} {sᴹ} c uᴹ aᴹ k n b e [ σᴹ ]ᴹ e' ≡ω
        compᴹ {Aᴹ = Aᴹ [ σᴹ ]Tᴹ} {Yᴹ} {rᴹ [ σᴹ ]Iᴹ} {sᴹ [ upI σᴹ ]Iᴹ} c' (uᴹ [ upF {rᴹ = sᴹ} (upI σᴹ) l ]ᴹ v) (aᴹ [ σᴹ ]ᴹ refl) k' n' b' e''
    comp-reachedᴹ : {Γ : Con} {Γᴹ : Conᴹ Γ} {A X : Ty Γ i} {r : Int Γ} {s : Int (Γ ▷I)} {u : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)} {a : Tm Γ A} {Aᴹ : Tyᴹ Γᴹ i A} {Xᴹ : Tyᴹ Γᴹ i X} {rᴹ : Intᴹ Γᴹ r} {sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s}
      (c : OnLine rᴹ sᴹ) (uᴹ : Tmᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) (Aᴹ [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ) u) (aᴹ : Tmᴹ Γᴹ Aᴹ a) (k : Starts rᴹ sᴹ) (n : Aside Aᴹ rᴹ sᴹ {fstω c} k) (b : Meets Aᴹ rᴹ sᴹ (fstω c) uᴹ aᴹ k n) (e : Xᴹ is Aᴹ)
      (f : rᴹ is-place finishᴹ) (l : Finishes sᴹ) (e' : Xᴹ is Aᴹ [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ [ sides-finishᴹ sᴹ {fstω c} {fstω f} l ]Tᴹ) →
      _≡ω_ {A = Σω (Tm Γ X) (Tmᴹ Γᴹ Xᴹ)} (_ , compᴹ {Aᴹ = Aᴹ} {Xᴹ} {rᴹ} {sᴹ} c uᴹ aᴹ k n b e) (_ , uᴹ [ sides-finishᴹ sᴹ {fstω c} {fstω f} l ]ᴹ e')
    comp-zeᴹ : {Γᴹ : Conᴹ Γ} {r : Int Γ} {s : Int (Γ ▷I)} {X : Ty Γ zero} {Xᴹ : Tyᴹ Γᴹ zero X} {rᴹ : Intᴹ Γᴹ r} {sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s}
      (c : OnLine rᴹ sᴹ) (x : ℕᴹ [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ is ℕᴹ) (y : ℕᴹ is ℕᴹ) (k : Starts rᴹ sᴹ) (n : Aside ℕᴹ rᴹ sᴹ {fstω c} k) (b : Meets ℕᴹ rᴹ sᴹ (fstω c) (zeᴹ x) (zeᴹ y) k n) (e : Xᴹ is ℕᴹ) →
      compᴹ {Aᴹ = ℕᴹ} {rᴹ = rᴹ} {sᴹ} c (zeᴹ x) (zeᴹ y) k n b e ≡ω zeᴹ e
    comp-suᴹ : {Γᴹ : Conᴹ Γ} {r : Int Γ} {s : Int (Γ ▷I)} {u : Tm (Γ ▷I ▷F s) ℕ} {a : Tm Γ ℕ} {X : Ty Γ zero} {Xᴹ : Tyᴹ Γᴹ zero X} {rᴹ : Intᴹ Γᴹ r} {sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s}
      (c : OnLine rᴹ sᴹ) (uᴹ : Tmᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) (ℕᴹ [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ) u) (i : ℕᴹ is ℕᴹ [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ [ idᴹ ]Tᴹ) (aᴹ : Tmᴹ Γᴹ ℕᴹ a) (x : ℕᴹ [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ is ℕᴹ) (y : ℕᴹ is ℕᴹ) (k : Starts rᴹ sᴹ)
      (n : Aside ℕᴹ rᴹ sᴹ {fstω c} k) (b : Meets ℕᴹ rᴹ sᴹ (fstω c) (suᴹ (uᴹ [ idᴹ ]ᴹ i) x) (suᴹ aᴹ y) k n) (b' : Meets ℕᴹ rᴹ sᴹ (fstω c) uᴹ aᴹ k n) (e : Xᴹ is ℕᴹ) →
      compᴹ {Aᴹ = ℕᴹ} {rᴹ = rᴹ} {sᴹ} c (suᴹ (uᴹ [ idᴹ ]ᴹ i) x) (suᴹ aᴹ y) k n b e ≡ω suᴹ (compᴹ {Aᴹ = ℕᴹ} {rᴹ = rᴹ} {sᴹ} c uᴹ aᴹ k n b' refl) e
