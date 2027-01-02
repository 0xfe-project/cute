module Valued.Faces (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Cubes.Faces Variables
open import Valued.Contexts Variables

infixl 5 _▷Fᵛ_ _,Fᵛ_

opaque
  unfolding pᵛ

  _▷Fᵛ_ : (Γ : Conᵛ) → Int ⌊ Γ ⌋ → Conᵛ
  Γ ▷Fᵛ r = both (Whole-con.syn Γ ▷F r) (faceᶜ (Whole-con.val Γ) r)

  syn-▷F : {r : Int ⌊ Γᵛ ⌋} → ⌊ Γᵛ ▷Fᵛ r ⌋ ≡ ⌊ Γᵛ ⌋ ▷F r
  syn-▷F = refl
{-# REWRITE syn-▷F #-}

opaque
  unfolding _▷Fᵛ_

  pFᵛ : {r : Int ⌊ Γᵛ ⌋} → Subᵛ (Γᵛ ▷Fᵛ r) Γᵛ
  pFᵛ {r = r} = both pF (outᶜ {r = r})

  _,Fᵛ_ : {r : Int ⌊ Γᵛ ⌋} (σ : Subᵛ Δᵛ Γᵛ) → r [ ⌊ σ ⌋ˢ ]I ≡ finish → Subᵛ Δᵛ (Γᵛ ▷Fᵛ r)
  _,Fᵛ_ {r = r} σ e = both (Whole-sub.syn σ ,F e) (intoᶜ {r = r} (Whole-sub.val σ) e)

  syn-pF : {r : Int ⌊ Γᵛ ⌋} → ⌊ pFᵛ {Γᵛ = Γᵛ} {r = r} ⌋ˢ ≡ pF {Γ = ⌊ Γᵛ ⌋} {r = r}
  syn-pF = refl
  syn-,F : {r : Int ⌊ Γᵛ ⌋} {σ : Subᵛ Δᵛ Γᵛ} {e : r [ ⌊ σ ⌋ˢ ]I ≡ finish} → ⌊ _,Fᵛ_ {r = r} σ e ⌋ˢ ≡ _,F_ {r = r} ⌊ σ ⌋ˢ e
  syn-,F = refl
{-# REWRITE syn-pF syn-,F #-}

opaque
  unfolding pFᵛ

  ,F∘ᵛ : {r : Int ⌊ Γᵛ ⌋} {σ : Subᵛ Δᵛ Γᵛ} {e : r [ ⌊ σ ⌋ˢ ]I ≡ finish} {δ : Subᵛ Θᵛ Δᵛ} → _,Fᵛ_ {r = r} σ e ∘ᵛ δ ≡ω _,Fᵛ_ {r = r} (σ ∘ᵛ δ) (cong (_[ ⌊ δ ⌋ˢ ]I) e)
  ,F∘ᵛ = refl
  pF∘ᵛ : {r : Int ⌊ Γᵛ ⌋} {σ : Subᵛ Δᵛ Γᵛ} {e : r [ ⌊ σ ⌋ˢ ]I ≡ finish} → pFᵛ ∘ᵛ (_,Fᵛ_ {r = r} σ e) ≡ω σ
  pF∘ᵛ = refl
  pqF∘ᵛ : {r : Int ⌊ Γᵛ ⌋} {σ : Subᵛ Δᵛ (Γᵛ ▷Fᵛ r)} {e : r [ pF ∘ ⌊ σ ⌋ˢ ]I ≡ finish} → _,Fᵛ_ {r = r} (pFᵛ ∘ᵛ σ) e ≡ω σ
  pqF∘ᵛ {r = r} {σ} = whole-sub (sub-equal _ _ λ Ψ γ x → face-equal {r = r} (go (Whole-sub.val σ) x))
    where
    whole-sub : ∀ {Δ Γ σ} {f g : Subᴹ (Whole-con.val Δ) (Whole-con.val Γ) σ} → f ≡ω g → _≡ω_ {A = Whole-sub Δ Γ} (both σ f) (both σ g)
    whole-sub refl = refl
{-# REWRITE ,F∘ᵛ pF∘ᵛ pqF∘ᵛ #-}

pqFᵛ : {r : Int ⌊ Γᵛ ⌋} {e : r [ pF {r = r} ]I ≡ finish} → _,Fᵛ_ {Γᵛ = Γᵛ} {r = r} (pFᵛ {Γᵛ = Γᵛ} {r = r}) e ≡ω idᵛ
pqFᵛ {Γᵛ = Γᵛ} {r} {e} = pqF∘ᵛ {Γᵛ = Γᵛ} {r = r} {σ = idᵛ} {e}
{-# REWRITE pqFᵛ #-}

_↑Fᵛ : {r : Int ⌊ Γᵛ ⌋} (σ : Subᵛ Δᵛ Γᵛ) → Subᵛ (Δᵛ ▷Fᵛ r [ ⌊ σ ⌋ˢ ]I) (Γᵛ ▷Fᵛ r)
_↑Fᵛ {r = r} σ = _,Fᵛ_ {r = r} (σ ∘ᵛ pFᵛ) on-face

into-face : {r : Int ⌊ Γᵛ ⌋} {σ σ' : Subᵛ Δᵛ Γᵛ} → σ ≡ω σ' → (e : r [ ⌊ σ ⌋ˢ ]I ≡ finish) (e' : r [ ⌊ σ' ⌋ˢ ]I ≡ finish) → _,Fᵛ_ {r = r} σ e ≡ω _,Fᵛ_ {r = r} σ' e'
into-face refl e e' = refl

-- On the sides, a side at the place where it is given is the side itself.
in-place : {s : Int (⌊ Γᵛ ⌋ ▷I)} {A : Tyᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) i} (t : Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) A) (e : s [ (pI ∘ pF) ,I (qI [ pF ]I) ]I ≡ finish) {X : Tyᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) i}
  (d : X ≡ω A [ _,Fᵛ_ {r = s} ((pIᵛ ∘ᵛ pFᵛ {r = s}) ,Iᵛ (qI [ pF ]I)) e ]ᵛᵀ) (d' : X ≡ω A) → t [ _,Fᵛ_ {r = s} ((pIᵛ ∘ᵛ pFᵛ {r = s}) ,Iᵛ (qI [ pF ]I)) e ]ᵛ d ≡ω t [ idᵛ ]ᵛ d'
in-place {s = s} {A} t e d d' = replaced (into-face {r = s} (from-partsᵛ (pFᵛ {r = s})) e on-face) d d'
  where
  replaced : ∀ {σ σ'} → σ ≡ω σ' → ∀ {X} (d : X ≡ω A [ σ ]ᵛᵀ) (d' : X ≡ω A [ σ' ]ᵛᵀ) → t [ σ ]ᵛ d ≡ω t [ σ' ]ᵛ d'
  replaced refl d d' = refl

-- A term on a face is itself where the face is reached by being on it.
on-itself : {r : Int ⌊ Γᵛ ⌋} {A : Tyᵛ (Γᵛ ▷Fᵛ r) i} (t : Tmᵛ (Γᵛ ▷Fᵛ r) A) (e : r [ pF ]I ≡ finish) → t [ _,Fᵛ_ {r = r} (pFᵛ {r = r}) e ]ᵛ refl ≡ω t
on-itself t e = refl
