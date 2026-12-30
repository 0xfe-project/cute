module Closed.Base where

open import Equality
open import Syntax
open import Model.Sorts
import Model.Substitutions

lev : Nat → Level
lev zero = lzero
lev (suc i) = lsuc (lev i)

record ⊤ω : Setω where
  constructor tt

-- A closed place is one of the two ends.
data End : Int ◇ → Set where
  at-start : End start
  at-finish : End finish

record Closed (A : Ty ◇ i) : Setω where
  constructor closed
  field term : Tm ◇ A
open Closed public

closed-equal : {A : Ty ◇ i} {s t : Tm ◇ A} → s ≡ t → closed s ≡ω closed t
closed-equal refl = refl

-- Everything is described by what it does to closed substitutions.
record Conᶜ (Γ : Con) : Setω₁ where
  constructor con
  field on : Sub ◇ Γ → Setω
open Conᶜ public

record Subᶜ (Δᴹ : Conᶜ Δ) (Γᴹ : Conᶜ Γ) (σ : Sub Δ Γ) : Setω where
  constructor sub
  field at : ∀ γ → on Δᴹ γ → on Γᴹ (σ ∘ γ)
open Subᶜ public

record Tyᶜ (Γᴹ : Conᶜ Γ) (i : Nat) (A : Ty Γ i) : Setω where
  constructor ty
  field of : ∀ γ → on Γᴹ γ → Tm ◇ (A [ γ ]T) → Set (lev i)
open Tyᶜ public

record Tmᶜ (Γᴹ : Conᶜ Γ) {A : Ty Γ i} (Aᴹ : Tyᶜ Γᴹ i A) (t : Tm Γ A) : Setω where
  constructor tm
  field value : ∀ γ γᴹ → of Aᴹ γ γᴹ (t [ γ ] refl)
open Tmᶜ public

record Intᶜ (Γᴹ : Conᶜ Γ) (r : Int Γ) : Setω where
  constructor int
  field end : ∀ γ → on Γᴹ γ → End (r [ γ ]I)
open Intᶜ public

sorts : Sorts
sorts = record { Conᴹ = Conᶜ ; Subᴹ = Subᶜ ; Tyᴹ = Tyᶜ ; Tmᴹ = Tmᶜ ; Intᴹ = Intᶜ }

open Sorts sorts public
open Model.Substitutions sorts public

-- Values can be moved to an equal type.
cast : {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ Γᴹ i B} (e : Bᴹ is Aᴹ) (γ : Sub ◇ Γ) (γᴹ : on Γᴹ γ)
  (u : Tm ◇ (A [ γ ]T)) → of Aᴹ γ γᴹ u → of Bᴹ γ γᴹ (u [ id ] cong (_[ γ ]T) (fstω e))
cast {i = i} {Γᴹ = Γᴹ} {A} {B} {Aᴹ} {Bᴹ} e γ γᴹ u uᴹ =
  carry {A = Σω _ (Tyᴹ Γᴹ i)} {x = A , Aᴹ} (λ X e → of (snd X) γ γᴹ (u [ id ] cong (_[ γ ]T) (sym (fstω e)))) uᴹ {B , Bᴹ} (symω e)

_[_]ᶜ : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {A : Ty Γ i} → Tyᴹ Γᴹ i A → {σ : Sub Δ Γ} → Subᴹ Δᴹ Γᴹ σ → Tyᴹ Δᴹ i (A [ σ ]T)
_[_]ᶜ Aᴹ {σ} σᴹ = ty λ γ γᴹ → of Aᴹ (σ ∘ γ) (at σᴹ γ γᴹ)

substitutions : Substitutions
substitutions = record
  { idᴹ = sub λ γ γᴹ → γᴹ
  ; _∘ᴹ_ = λ {δ = δ} σᴹ δᴹ → sub λ γ γᴹ → at σᴹ (δ ∘ γ) (at δᴹ γ γᴹ)
  ; _[_]Tᴹ = λ Aᴹ σᴹ → Aᴹ [ σᴹ ]ᶜ
  ; _[_]ᴹ_ = λ {t = t} {σ = σ} tᴹ σᴹ e → tm λ γ γᴹ → cast e γ γᴹ (t [ σ ∘ γ ] refl) (value tᴹ (σ ∘ γ) (at σᴹ γ γᴹ))
  ; _[_]Iᴹ = λ {σ = σ} rᴹ σᴹ → int λ γ γᴹ → end rᴹ (σ ∘ γ) (at σᴹ γ γᴹ)
  ; assᴹ = refl
  ; idlᴹ = refl
  ; idrᴹ = refl
  ; [id]Tᴹ = refl
  ; [∘]Tᴹ = refl
  ; [id]Iᴹ = refl
  ; [∘]Iᴹ = refl
  ; [id]tᴹ = λ e → refl
  ; [∘]tᴹ = λ { refl refl e'' → refl }
  }
