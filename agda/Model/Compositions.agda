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
open import Syntax.Compositions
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

-- The base is where the sides start.
Meets : {Γᴹ : Conᴹ Γ} {r : Int Γ} {s : Int (Γ ▷I)} (rᴹ : Intᴹ Γᴹ r) (sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s) (c : s ≡ r [ pI ]I) {u : Tm (Γ ▷I ▷F s) ℕ} {a : Tm Γ ℕ} →
  Tmᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) ℕᴹ u → Tmᴹ Γᴹ ℕᴹ a → (k : Starts rᴹ sᴹ) → ℕᴹ is ℕᴹ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ → ℕᴹ is ℕᴹ [ sides-startᴹ rᴹ sᴹ {c} k ]Tᴹ → Prop
Meets {Γ = Γ} {Γᴹ = Γᴹ} {r} rᴹ sᴹ c uᴹ aᴹ k m n =
  _≡ω_ {A = Σω (Tm (Γ ▷F r) ℕ) (Tmᴹ (Γᴹ ▷Fᴹ rᴹ) ℕᴹ)} (_ , aᴹ [ pFᴹ ]ᴹ m) (_ , uᴹ [ sides-startᴹ rᴹ sᴹ {c} k ]ᴹ n)

record Compositions : Setω₁ where
  field
    hcompᴹ : {Γᴹ : Conᴹ Γ} {r : Int Γ} {s : Int (Γ ▷I)} {u : Tm (Γ ▷I ▷F s) ℕ} {a : Tm Γ ℕ} {X : Ty Γ zero} {Xᴹ : Tyᴹ Γᴹ zero X} {rᴹ : Intᴹ Γᴹ r} {sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s}
      (c : OnLine rᴹ sᴹ) (uᴹ : Tmᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) ℕᴹ u) (aᴹ : Tmᴹ Γᴹ ℕᴹ a) (k : Starts rᴹ sᴹ) (m : ℕᴹ is ℕᴹ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ)
      (n : ℕᴹ is ℕᴹ [ sides-startᴹ rᴹ sᴹ {fstω c} k ]Tᴹ) (b : Meets rᴹ sᴹ (fstω c) uᴹ aᴹ k m n) (e : Xᴹ is ℕᴹ) → Tmᴹ Γᴹ Xᴹ (hcomp (fstω c) u a (fstω b) (fstω e))
    hcomp[]ᴹ : {Γ Δ : Con} {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {r : Int Γ} {s : Int (Γ ▷I)} {u : Tm (Γ ▷I ▷F s) ℕ} {a : Tm Γ ℕ} {X : Ty Γ zero} {Xᴹ : Tyᴹ Γᴹ zero X} {rᴹ : Intᴹ Γᴹ r} {sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s}
      (c : OnLine rᴹ sᴹ) (uᴹ : Tmᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) ℕᴹ u) (aᴹ : Tmᴹ Γᴹ ℕᴹ a) (k : Starts rᴹ sᴹ) (m : ℕᴹ is ℕᴹ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ)
      (n : ℕᴹ is ℕᴹ [ sides-startᴹ rᴹ sᴹ {fstω c} k ]Tᴹ) (b : Meets rᴹ sᴹ (fstω c) uᴹ aᴹ k m n) (e : Xᴹ is ℕᴹ)
      {σ : Sub Δ Γ} {σᴹ : Subᴹ Δᴹ Γᴹ σ} {Y : Ty Δ zero} {Yᴹ : Tyᴹ Δᴹ zero Y} (e' : Yᴹ is Xᴹ [ σᴹ ]Tᴹ)
      (c' : OnLine (rᴹ [ σᴹ ]Iᴹ) (sᴹ [ upI σᴹ ]Iᴹ)) (l : Keeps sᴹ (upI σᴹ)) (v : ℕᴹ is ℕᴹ [ upF {rᴹ = sᴹ} (upI σᴹ) l ]Tᴹ) (w : ℕᴹ is ℕᴹ [ σᴹ ]Tᴹ)
      (k' : Starts (rᴹ [ σᴹ ]Iᴹ) (sᴹ [ upI σᴹ ]Iᴹ)) (m' : ℕᴹ is ℕᴹ [ pFᴹ {rᴹ = rᴹ [ σᴹ ]Iᴹ} ]Tᴹ)
      (n' : ℕᴹ is ℕᴹ [ sides-startᴹ (rᴹ [ σᴹ ]Iᴹ) (sᴹ [ upI σᴹ ]Iᴹ) {fstω c'} k' ]Tᴹ)
      (b' : Meets (rᴹ [ σᴹ ]Iᴹ) (sᴹ [ upI σᴹ ]Iᴹ) (fstω c') (uᴹ [ upF {rᴹ = sᴹ} (upI σᴹ) l ]ᴹ v) (aᴹ [ σᴹ ]ᴹ w) k' m' n') (e'' : Yᴹ is ℕᴹ) →
      hcompᴹ {rᴹ = rᴹ} {sᴹ} c uᴹ aᴹ k m n b e [ σᴹ ]ᴹ e' ≡ω
        hcompᴹ {rᴹ = rᴹ [ σᴹ ]Iᴹ} {sᴹ [ upI σᴹ ]Iᴹ} c' (uᴹ [ upF {rᴹ = sᴹ} (upI σᴹ) l ]ᴹ v) (aᴹ [ σᴹ ]ᴹ w) k' m' n' b' e''
    hcomp-zeᴹ : {Γᴹ : Conᴹ Γ} {r : Int Γ} {s : Int (Γ ▷I)} {X : Ty Γ zero} {Xᴹ : Tyᴹ Γᴹ zero X} {rᴹ : Intᴹ Γᴹ r} {sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s}
      (c : OnLine rᴹ sᴹ) (x : ℕᴹ is ℕᴹ) (y : ℕᴹ is ℕᴹ) (k : Starts rᴹ sᴹ) (m : ℕᴹ is ℕᴹ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ)
      (n : ℕᴹ is ℕᴹ [ sides-startᴹ rᴹ sᴹ {fstω c} k ]Tᴹ) (b : Meets rᴹ sᴹ (fstω c) (zeᴹ x) (zeᴹ y) k m n) (e : Xᴹ is ℕᴹ) →
      hcompᴹ {rᴹ = rᴹ} {sᴹ} c (zeᴹ x) (zeᴹ y) k m n b e ≡ω zeᴹ e
    hcomp-suᴹ : {Γᴹ : Conᴹ Γ} {r : Int Γ} {s : Int (Γ ▷I)} {u : Tm (Γ ▷I ▷F s) ℕ} {a : Tm Γ ℕ} {X : Ty Γ zero} {Xᴹ : Tyᴹ Γᴹ zero X} {rᴹ : Intᴹ Γᴹ r} {sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s}
      (c : OnLine rᴹ sᴹ) (uᴹ : Tmᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) ℕᴹ u) (aᴹ : Tmᴹ Γᴹ ℕᴹ a) (x : ℕᴹ is ℕᴹ) (y : ℕᴹ is ℕᴹ) (k : Starts rᴹ sᴹ) (m : ℕᴹ is ℕᴹ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ)
      (n : ℕᴹ is ℕᴹ [ sides-startᴹ rᴹ sᴹ {fstω c} k ]Tᴹ) (b : Meets rᴹ sᴹ (fstω c) (suᴹ uᴹ x) (suᴹ aᴹ y) k m n) (b' : Meets rᴹ sᴹ (fstω c) uᴹ aᴹ k m n) (e : Xᴹ is ℕᴹ) →
      hcompᴹ {rᴹ = rᴹ} {sᴹ} c (suᴹ uᴹ x) (suᴹ aᴹ y) k m n b e ≡ω suᴹ (hcompᴹ {rᴹ = rᴹ} {sᴹ} c uᴹ aᴹ k m n b' refl) e
    hcomp-reachedᴹ : {Γ : Con} {Γᴹ : Conᴹ Γ} {r : Int Γ} {s : Int (Γ ▷I)} {u : Tm (Γ ▷I ▷F s) ℕ} {a : Tm Γ ℕ} {X : Ty Γ zero} {Xᴹ : Tyᴹ Γᴹ zero X} {rᴹ : Intᴹ Γᴹ r} {sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s}
      (c : OnLine rᴹ sᴹ) (uᴹ : Tmᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) ℕᴹ u) (aᴹ : Tmᴹ Γᴹ ℕᴹ a) (k : Starts rᴹ sᴹ) (m : ℕᴹ is ℕᴹ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ)
      (n : ℕᴹ is ℕᴹ [ sides-startᴹ rᴹ sᴹ {fstω c} k ]Tᴹ) (b : Meets rᴹ sᴹ (fstω c) uᴹ aᴹ k m n) (e : Xᴹ is ℕᴹ)
      (f : rᴹ is-place finishᴹ) (l : Finishes sᴹ) (e' : Xᴹ is ℕᴹ [ sides-finishᴹ sᴹ {fstω c} {fstω f} l ]Tᴹ) →
      _≡ω_ {A = Σω (Tm Γ X) (Tmᴹ Γᴹ Xᴹ)} (_ , hcompᴹ {rᴹ = rᴹ} {sᴹ} c uᴹ aᴹ k m n b e) (_ , uᴹ [ sides-finishᴹ sᴹ {fstω c} {fstω f} l ]ᴹ e')
