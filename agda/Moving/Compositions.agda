import Cubes.Decisions

module Moving.Compositions (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Model.Sorts using (Σω; _,_; fstω)
open import Cubes.KanTypes Variables using (raw)
import Cubes.Splits
import Cubes.Contexts
open import Moving.Base Variables
open import Moving.Whole Variables
open import Moving.Faces Variables decisions
open import Moving.Numbers Variables decisions using (numbers)
open import Valued.Contexts Variables using (Whole-ty; Whole-tm; Tmᵛ; both; pIᵛ; _∘ᵛ_; ⌊_⌋ᵗ)
open import Valued.Faces Variables using (pFᵛ)
open import Valued.Moves Variables using (type-of; transpᵛ)
open import Valued.Joins Variables using (Starts; same-terms; compᵛ; comp[]ᵛ; comp-reachedᵛ)
open import Model.Places sorts substitutions contexts
open Places places
open import Model.Faces sorts substitutions contexts places
open Faces faces
open import Model.Compositions sorts substitutions contexts places faces numbers hiding (Starts)
import Model.Compositions sorts substitutions contexts places faces numbers as C

opaque
  unfolding compᵛ type-of pIᵛ pFᵛ

  terms-are : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {Aᴷ : Tyᴹ Γᴹ i A} {t u : Tm Γ A} {tᴹ : Tmᴹ Γᴹ Aᴷ t} {uᴹ : Tmᴹ Γᴹ Aᴷ u} → _≡ω_ {A = Σω (Tm Γ A) (Tmᴹ Γᴹ Aᴷ)} (_ , tᴹ) (_ , uᴹ) →
    _≡ω_ {A = Whole-tm (with-con Γᴹ) (with-ty Aᴷ)} (both t tᴹ) (both u uᴹ)
  terms-are refl = refl

  comp-with : {Γᴹ : Conᴹ Γ} {A X : Ty Γ i} {r : Int Γ} {s : Int (Γ ▷I)} {u : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)} {a : Tm Γ A} (Aᴷ : Tyᴹ Γᴹ i A) (Xᴷ : Tyᴹ Γᴹ i X) (rᴹ : Intᴹ Γᴹ r) (sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s)
    (c : OnLine rᴹ sᴹ) (uᴹ : Tmᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) (Aᴷ [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ) u) (aᴹ : Tmᴹ Γᴹ Aᴷ a) (k : C.Starts rᴹ sᴹ) (n : Aside Aᴷ rᴹ sᴹ {fstω c} k) (b : Meets Aᴷ rᴹ sᴹ (fstω c) uᴹ aᴹ k n) (e : Xᴷ is Aᴷ) →
    Tmᴹ Γᴹ Xᴷ (comp {A = A} {r} {s} (fstω c) u a (fstω b) (fstω e))
  comp-with {Γᴹ = Γᴹ} {r = r} {s} Aᴷ Xᴷ rᴹ sᴹ c uᴹ aᴹ k n b e =
    Whole-tm.val (compᵛ {Γᵛ = with-con Γᴹ} (with-kan Aᴷ) {r} {s} (fstω c) (both _ uᴹ) (both _ aᴹ) (terms-are {Aᴷ = Aᴷ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ} b) {with-ty Xᴷ} (ty-is e))

  comp-with-[] : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {A X : Ty Γ i} {r : Int Γ} {s : Int (Γ ▷I)} {u : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)} {a : Tm Γ A} (Aᴷ : Tyᴹ Γᴹ i A) (Xᴷ : Tyᴹ Γᴹ i X) (rᴹ : Intᴹ Γᴹ r) (sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s)
    (c : OnLine rᴹ sᴹ) (uᴹ : Tmᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) (Aᴷ [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ) u) (aᴹ : Tmᴹ Γᴹ Aᴷ a) (k : C.Starts rᴹ sᴹ) (n : Aside Aᴷ rᴹ sᴹ {fstω c} k) (b : Meets Aᴷ rᴹ sᴹ (fstω c) uᴹ aᴹ k n) (e : Xᴷ is Aᴷ)
    {σ : Sub Δ Γ} (σᴹ : Subᴹ Δᴹ Γᴹ σ) {Y : Ty Δ i} (Yᴷ : Tyᴹ Δᴹ i Y) (e' : Yᴷ is Xᴷ [ σᴹ ]Tᴹ)
    (c' : OnLine (rᴹ [ σᴹ ]Iᴹ) (sᴹ [ upI σᴹ ]Iᴹ)) (l : Keeps sᴹ (upI σᴹ)) (v : Aᴷ [ σᴹ ]Tᴹ [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ is Aᴷ [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ [ upF {rᴹ = sᴹ} (upI σᴹ) l ]Tᴹ)
    (k' : C.Starts (rᴹ [ σᴹ ]Iᴹ) (sᴹ [ upI σᴹ ]Iᴹ)) (n' : Aside (Aᴷ [ σᴹ ]Tᴹ) (rᴹ [ σᴹ ]Iᴹ) (sᴹ [ upI σᴹ ]Iᴹ) {fstω c'} k')
    (b' : Meets (Aᴷ [ σᴹ ]Tᴹ) (rᴹ [ σᴹ ]Iᴹ) (sᴹ [ upI σᴹ ]Iᴹ) (fstω c') (_[_]ᴹ_ {Aᴹ = Aᴷ [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ} {Bᴹ = Aᴷ [ σᴹ ]Tᴹ [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ [ upI σᴹ ]Iᴹ} ]Tᴹ} uᴹ (upF {rᴹ = sᴹ} (upI σᴹ) l) v) (_[_]ᴹ_ {Aᴹ = Aᴷ} {Bᴹ = Aᴷ [ σᴹ ]Tᴹ} aᴹ σᴹ refl) k' n') (e'' : Yᴷ is Aᴷ [ σᴹ ]Tᴹ) →
    _[_]ᴹ_ {Aᴹ = Xᴷ} {Bᴹ = Yᴷ} (comp-with Aᴷ Xᴷ rᴹ sᴹ c uᴹ aᴹ k n b e) σᴹ e' ≡ω
      comp-with (Aᴷ [ σᴹ ]Tᴹ) Yᴷ (rᴹ [ σᴹ ]Iᴹ) (sᴹ [ upI σᴹ ]Iᴹ) c' (_[_]ᴹ_ {Aᴹ = Aᴷ [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ} {Bᴹ = Aᴷ [ σᴹ ]Tᴹ [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ [ upI σᴹ ]Iᴹ} ]Tᴹ} uᴹ (upF {rᴹ = sᴹ} (upI σᴹ) l) v) (_[_]ᴹ_ {Aᴹ = Aᴷ} {Bᴹ = Aᴷ [ σᴹ ]Tᴹ} aᴹ σᴹ refl) k' n' b' e''
  comp-with-[] {Γᴹ = Γᴹ} {Δᴹ} {r = r} {s} Aᴷ Xᴷ rᴹ sᴹ c uᴹ aᴹ k n b e σᴹ Yᴷ e' c' l v k' n' b' e'' =
    value-of {Aᴷ = Yᴷ} (comp[]ᵛ {Γᵛ = with-con Γᴹ} {Δᵛ = with-con Δᴹ} {A = with-kan Aᴷ} {r} {s} {fstω c} {both _ uᴹ} {both _ aᴹ} {terms-are {Aᴷ = Aᴷ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ} b} {with-ty Xᴷ} {ty-is e} {with-sub σᴹ} {with-ty Yᴷ} {ty-is e'})

  comp-with-reached : {Γᴹ : Conᴹ Γ} {A X : Ty Γ i} {r : Int Γ} {s : Int (Γ ▷I)} {u : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)} {a : Tm Γ A} (Aᴷ : Tyᴹ Γᴹ i A) (Xᴷ : Tyᴹ Γᴹ i X) (rᴹ : Intᴹ Γᴹ r) (sᴹ : Intᴹ (Γᴹ ▷Iᴹ) s)
    (c : OnLine rᴹ sᴹ) (uᴹ : Tmᴹ (Γᴹ ▷Iᴹ ▷Fᴹ sᴹ) (Aᴷ [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ) u) (aᴹ : Tmᴹ Γᴹ Aᴷ a) (k : C.Starts rᴹ sᴹ) (n : Aside Aᴷ rᴹ sᴹ {fstω c} k) (b : Meets Aᴷ rᴹ sᴹ (fstω c) uᴹ aᴹ k n) (e : Xᴷ is Aᴷ)
    (f : rᴹ is-place finishᴹ) (l : Finishes sᴹ) (e' : Xᴷ is Aᴷ [ pIᴹ ∘ᴹ pFᴹ ]Tᴹ [ sides-finishᴹ sᴹ {fstω c} {fstω f} l ]Tᴹ) →
    _≡ω_ {A = Σω (Tm Γ X) (Tmᴹ Γᴹ Xᴷ)} (_ , comp-with Aᴷ Xᴷ rᴹ sᴹ c uᴹ aᴹ k n b e) (_ , _[_]ᴹ_ {Aᴹ = Aᴷ [ pIᴹ ∘ᴹ pFᴹ {rᴹ = sᴹ} ]Tᴹ} {Bᴹ = Xᴷ} uᴹ (sides-finishᴹ sᴹ {fstω c} {fstω f} l) e')
  comp-with-reached {Γᴹ = Γᴹ} {r = r} {s} Aᴷ Xᴷ rᴹ sᴹ c uᴹ aᴹ k n b e f l e' =
    parts-of {Aᴷ = Xᴷ} (comp-reachedᵛ {Γᵛ = with-con Γᴹ} {A = with-kan Aᴷ} {r} {s} {fstω c} {both _ uᴹ} {both _ aᴹ} {terms-are {Aᴷ = Aᴷ [ pFᴹ {rᴹ = rᴹ} ]Tᴹ} b} {with-ty Xᴷ} {ty-is e} (fstω f))
