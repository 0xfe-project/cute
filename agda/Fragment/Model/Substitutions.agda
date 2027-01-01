open import Fragment.Model.Sorts

module Fragment.Model.Substitutions (S : Sorts) where

open import Equality
open import Fragment.Contexts
open Sorts S

infix 4 _is_
_is_ : {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} → Tyᴹ Γᴹ i B → Tyᴹ Γᴹ i A → Prop
_is_ {Γ = Γ} {i = i} {Γᴹ = Γᴹ} {A} {B} Bᴹ Aᴹ = _≡ω_ {A = Σω (Ty Γ i) (Tyᴹ Γᴹ i)} (B , Bᴹ) (A , Aᴹ)

variable
  Γᴹ Δᴹ Θᴹ Ξᴹ : Conᴹ Γ
  σ : Sub Δ Γ
  δ : Sub Θ Δ
  ν : Sub Ξ Θ
  σᴹ δᴹ νᴹ : Subᴹ Δᴹ Γᴹ σ
  Aᴹ Bᴹ Cᴹ Dᴹ Xᴹ Yᴹ Zᴹ : Tyᴹ Γᴹ i A
  t u n x y z : Tm Γ A
  tᴹ uᴹ nᴹ xᴹ yᴹ zᴹ : Tmᴹ Γᴹ Aᴹ t
  r : Int Γ
  rᴹ : Intᴹ Γᴹ r

record Substitutions : Setω₁ where
  infixr 7 _∘ᴹ_
  infixl 8 _[_]Tᴹ _[_]ᴹ_ _[_]Iᴹ
  field
    idᴹ : Subᴹ Γᴹ Γᴹ id
    _∘ᴹ_ : Subᴹ Δᴹ Γᴹ σ → Subᴹ Θᴹ Δᴹ δ → Subᴹ Θᴹ Γᴹ (σ ∘ δ)
    _[_]Tᴹ : Tyᴹ Γᴹ i A → Subᴹ Δᴹ Γᴹ σ → Tyᴹ Δᴹ i (A [ σ ]T)
    _[_]ᴹ_ : Tmᴹ Γᴹ Aᴹ t → (σᴹ : Subᴹ Δᴹ Γᴹ σ) (e : Bᴹ is Aᴹ [ σᴹ ]Tᴹ) → Tmᴹ Δᴹ Bᴹ (t [ σ ] fstω e)
    _[_]Iᴹ : Intᴹ Γᴹ r → Subᴹ Δᴹ Γᴹ σ → Intᴹ Δᴹ (r [ σ ]I)
    assᴹ : (σᴹ ∘ᴹ δᴹ) ∘ᴹ νᴹ ≡ω σᴹ ∘ᴹ (δᴹ ∘ᴹ νᴹ)
    idlᴹ : idᴹ ∘ᴹ σᴹ ≡ω σᴹ
    idrᴹ : σᴹ ∘ᴹ idᴹ ≡ω σᴹ
    [id]Tᴹ : Aᴹ [ idᴹ ]Tᴹ ≡ω Aᴹ
    [∘]Tᴹ : Aᴹ [ σᴹ ]Tᴹ [ δᴹ ]Tᴹ ≡ω Aᴹ [ σᴹ ∘ᴹ δᴹ ]Tᴹ
    [id]Iᴹ : rᴹ [ idᴹ ]Iᴹ ≡ω rᴹ
    [∘]Iᴹ : rᴹ [ σᴹ ]Iᴹ [ δᴹ ]Iᴹ ≡ω rᴹ [ σᴹ ∘ᴹ δᴹ ]Iᴹ
    [id]tᴹ : (e : Aᴹ is Aᴹ [ idᴹ ]Tᴹ) → tᴹ [ idᴹ ]ᴹ e ≡ω tᴹ
    [∘]tᴹ : (e : Xᴹ is Aᴹ [ σᴹ ]Tᴹ) (e' : Yᴹ is Xᴹ [ δᴹ ]Tᴹ) (e'' : Yᴹ is Aᴹ [ σᴹ ∘ᴹ δᴹ ]Tᴹ) →
      (tᴹ [ σᴹ ]ᴹ e) [ δᴹ ]ᴹ e' ≡ω tᴹ [ σᴹ ∘ᴹ δᴹ ]ᴹ e''
