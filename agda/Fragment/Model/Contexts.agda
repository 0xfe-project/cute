open import Fragment.Model.Sorts
import Fragment.Model.Substitutions as V

module Fragment.Model.Contexts (S : Sorts) (K : V.Substitutions S) where

open import Equality
open import Fragment.Contexts
open Sorts S
open V S
open Substitutions K

record Contexts : Setω₁ where
  infixl 5 _▷ᴹ_ _▷Iᴹ
  infixl 5 _,ᴹ_[_] _,Iᴹ_
  field
    ◇ᴹ : Conᴹ ◇
    εᴹ : Subᴹ Γᴹ ◇ᴹ ε
    ε∘ᴹ : εᴹ ∘ᴹ σᴹ ≡ω εᴹ
    ◇ηᴹ : {σᴹ : Subᴹ Γᴹ ◇ᴹ σ} → _≡ω_ {A = Σω (Sub Γ ◇) (Subᴹ Γᴹ ◇ᴹ)} (σ , σᴹ) (ε , εᴹ)

    _▷ᴹ_ : (Γᴹ : Conᴹ Γ) → Tyᴹ Γᴹ i A → Conᴹ (Γ ▷ A)
    pᴹ : Subᴹ (Γᴹ ▷ᴹ Aᴹ) Γᴹ p
    qᴹ : {Γᴹ : Conᴹ Γ} {Aᴹ : Tyᴹ Γᴹ i A} {Xᴹ : Tyᴹ (Γᴹ ▷ᴹ Aᴹ) i X} (e : Xᴹ is Aᴹ [ pᴹ ]Tᴹ) → Tmᴹ (Γᴹ ▷ᴹ Aᴹ) Xᴹ (q (fstω e))
    _,ᴹ_[_] : (σᴹ : Subᴹ Δᴹ Γᴹ σ) → Tmᴹ Δᴹ Xᴹ t → (e : Xᴹ is Aᴹ [ σᴹ ]Tᴹ) → Subᴹ Δᴹ (Γᴹ ▷ᴹ Aᴹ) (σ , t [ fstω e ])
    ,∘ᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {σᴹ : Subᴹ Δᴹ Γᴹ σ} {Xᴹ : Tyᴹ Δᴹ i X} {tᴹ : Tmᴹ Δᴹ Xᴹ t} {δᴹ : Subᴹ Θᴹ Δᴹ δ}
      (e : Xᴹ is Aᴹ [ σᴹ ]Tᴹ) (a : Xᴹ [ δᴹ ]Tᴹ is Aᴹ [ σᴹ ∘ᴹ δᴹ ]Tᴹ) →
      (_,ᴹ_[_] {Aᴹ = Aᴹ} σᴹ tᴹ e) ∘ᴹ δᴹ ≡ω (σᴹ ∘ᴹ δᴹ) ,ᴹ tᴹ [ δᴹ ]ᴹ refl [ a ]
    p∘ᴹ : {Aᴹ : Tyᴹ Γᴹ i A} (e : Xᴹ is Aᴹ [ σᴹ ]Tᴹ) → pᴹ ∘ᴹ (_,ᴹ_[_] {Aᴹ = Aᴹ} σᴹ tᴹ e) ≡ω σᴹ
    q[]ᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {σᴹ : Subᴹ Δᴹ Γᴹ σ} {Zᴹ : Tyᴹ Δᴹ i C} {tᴹ : Tmᴹ Δᴹ Zᴹ t} {Xᴹ : Tyᴹ (Γᴹ ▷ᴹ Aᴹ) i X}
      {Yᴹ : Tyᴹ Δᴹ i Y} (e : Zᴹ is Aᴹ [ σᴹ ]Tᴹ) (a : Xᴹ is Aᴹ [ pᴹ ]Tᴹ) (b : Yᴹ is Xᴹ [ _,ᴹ_[_] {Aᴹ = Aᴹ} σᴹ tᴹ e ]Tᴹ)
      (c : Yᴹ is Zᴹ [ idᴹ ]Tᴹ) →
      qᴹ a [ _,ᴹ_[_] {Aᴹ = Aᴹ} σᴹ tᴹ e ]ᴹ b ≡ω tᴹ [ idᴹ ]ᴹ c
    pqᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {Xᴹ : Tyᴹ (Γᴹ ▷ᴹ Aᴹ) i X} (a b : Xᴹ is Aᴹ [ pᴹ ]Tᴹ) → _,ᴹ_[_] {Aᴹ = Aᴹ} pᴹ (qᴹ a) b ≡ω idᴹ
    pq∘ᴹ : {Aᴹ : Tyᴹ Γᴹ i A} {Xᴹ : Tyᴹ (Γᴹ ▷ᴹ Aᴹ) i X} {σᴹ : Subᴹ Δᴹ (Γᴹ ▷ᴹ Aᴹ) σ} {Yᴹ : Tyᴹ Δᴹ i Y}
      (a : Xᴹ is Aᴹ [ pᴹ ]Tᴹ) (b : Yᴹ is Xᴹ [ σᴹ ]Tᴹ) (c : Yᴹ is Aᴹ [ pᴹ ∘ᴹ σᴹ ]Tᴹ) →
      _,ᴹ_[_] {Aᴹ = Aᴹ} (pᴹ ∘ᴹ σᴹ) (qᴹ a [ σᴹ ]ᴹ b) c ≡ω σᴹ

    _▷Iᴹ : Conᴹ Γ → Conᴹ (Γ ▷I)
    pIᴹ : Subᴹ (Γᴹ ▷Iᴹ) Γᴹ pI
    qIᴹ : Intᴹ (Γᴹ ▷Iᴹ) qI
    _,Iᴹ_ : Subᴹ Δᴹ Γᴹ σ → Intᴹ Δᴹ r → Subᴹ Δᴹ (Γᴹ ▷Iᴹ) (σ ,I r)
    startᴹ : Intᴹ Γᴹ start
    finishᴹ : Intᴹ Γᴹ finish
    ,I∘ᴹ : (σᴹ ,Iᴹ rᴹ) ∘ᴹ δᴹ ≡ω (σᴹ ∘ᴹ δᴹ) ,Iᴹ (rᴹ [ δᴹ ]Iᴹ)
    pI∘ᴹ : pIᴹ ∘ᴹ (σᴹ ,Iᴹ rᴹ) ≡ω σᴹ
    qI[]ᴹ : qIᴹ [ σᴹ ,Iᴹ rᴹ ]Iᴹ ≡ω rᴹ
    pqIᴹ : _,Iᴹ_ {Γᴹ = Γᴹ} pIᴹ qIᴹ ≡ω idᴹ
    pqI∘ᴹ : {σᴹ : Subᴹ Δᴹ (Γᴹ ▷Iᴹ) σ} → (pIᴹ ∘ᴹ σᴹ) ,Iᴹ (qIᴹ [ σᴹ ]Iᴹ) ≡ω σᴹ
    start[]ᴹ : startᴹ [ σᴹ ]Iᴹ ≡ω startᴹ
    finish[]ᴹ : finishᴹ [ σᴹ ]Iᴹ ≡ω finishᴹ
