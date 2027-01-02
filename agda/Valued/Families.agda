module Valued.Families (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables

-- A type that depends on another one, both with their moves
record Familyᵛ (Γ : Conᵛ) (i : Nat) : Setω where
  constructor familyᵛ
  field
    domᵛ : Kan Γ i
    codᵛ : Kan (Γ ▷ᵛ type-of domᵛ) i
open Familyᵛ public

_[_]ᶠ : Familyᵛ Γᵛ i → Subᵛ Δᵛ Γᵛ → Familyᵛ Δᵛ i
F [ σ ]ᶠ = familyᵛ (domᵛ F [ σ ]ᴷᵛ) (codᵛ F [ σ ↑ᵛ ]ᴷᵛ)

Unchangingᶠ : Familyᵛ (Γᵛ ▷Iᵛ) i → Int ⌊ Γᵛ ⌋ → Prop
Unchangingᶠ F r = F [ pFᵛ {r = r} ↑Iᵛ ]ᶠ ≡ω F [ (pFᵛ {r = r} ∘ᵛ pIᵛ) ,Iᵛ start ]ᶠ

moved-family : {F : Familyᵛ (Γᵛ ▷Iᵛ) i} {r : Int ⌊ Γᵛ ⌋} → Unchangingᶠ F r → (σ : Subᵛ Δᵛ Γᵛ) → Unchangingᶠ (F [ σ ↑Iᵛ ]ᶠ) (r [ ⌊ σ ⌋ˢ ]I)
moved-family {r = r} c σ = congω (_[ (_↑Fᵛ {r = r} σ) ↑Iᵛ ]ᶠ) c

plain-family : Familyᵛ Γᵛ i → Family ⌊ Γᵛ ⌋ i
plain-family F = family ⌊ type-of (domᵛ F) ⌋ᵀ ⌊ type-of (codᵛ F) ⌋ᵀ

plain-unchanging : {F : Familyᵛ (Γᵛ ▷Iᵛ) i} {r : Int ⌊ Γᵛ ⌋} → Unchangingᶠ F r → Unchanging₂ (plain-family F) r
plain-unchanging c = plain-same c
  where
  plain-same : ∀ {Γᵛ} {F G : Familyᵛ Γᵛ i} → F ≡ω G → plain-family F ≡ plain-family G
  plain-same refl = refl

same-resultᵛ : {F G : Familyᵛ Γᵛ i} → F ≡ω G → (σ : Subᵛ Δᵛ Γᵛ) (v : Tmᵛ Δᵛ (type-of (domᵛ F) [ σ ]ᵛᵀ)) (w : Tmᵛ Δᵛ (type-of (domᵛ G) [ σ ]ᵛᵀ)) (e : type-of (domᵛ F) [ σ ]ᵛᵀ ≡ω type-of (domᵛ G) [ σ ]ᵛᵀ) → v ≡ω w [ idᵛ ]ᵛ e →
  codᵛ F [ _,_[_]ᵛ {A = type-of (domᵛ F)} σ v refl ]ᴷᵛ ≡ω codᵛ G [ _,_[_]ᵛ {A = type-of (domᵛ G)} σ w refl ]ᴷᵛ
same-resultᵛ refl σ v w e refl = refl

family-∘ : (F : Familyᵛ Γᵛ i) (σ : Subᵛ Δᵛ Γᵛ) (δ : Subᵛ Θᵛ Δᵛ) → F [ σ ]ᶠ [ δ ]ᶠ ≡ω F [ σ ∘ᵛ δ ]ᶠ
family-∘ F σ δ = refl

family-id : (F : Familyᵛ Γᵛ i) → F [ idᵛ ]ᶠ ≡ω F
family-id F = refl

-- A line that stays the same everywhere is the same as its start.
constant-family : {F : Familyᵛ (Γᵛ ▷Iᵛ) i} {r : Int ⌊ Γᵛ ⌋} → Unchangingᶠ F r → r ≡ finish → F ≡ω F [ ⟨ start ⟩Iᵛ ]ᶠ [ pIᵛ ]ᶠ
constant-family {Γᵛ = Γ} {i = i} {F = F} {r} c f = transω (symω (family-∘ F (pFᵛ {r = r} ↑Iᵛ) reached-line)) (transω (congω (λ (G : Familyᵛ (Γ ▷Fᵛ r ▷Iᵛ) i) → G [ reached-line ]ᶠ) c)
    (transω (family-∘ F ((pFᵛ {r = r} ∘ᵛ pIᵛ) ,Iᵛ start) reached-line) (symω (family-∘ F ⟨ start ⟩Iᵛ pIᵛ))))
  where
  reached-line : Subᵛ (Γ ▷Iᵛ) (Γ ▷Fᵛ r ▷Iᵛ)
  reached-line = _,Fᵛ_ {r = r} idᵛ f ↑Iᵛ
