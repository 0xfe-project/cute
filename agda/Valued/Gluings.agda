import Cubes.Decisions

module Valued.Gluings (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Agda.Primitive using (Propω)
open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Terms.EndFaces
open import Terms.Equivalences
open import Terms.Gluing using (Source; given; composed; _[_]ˢ; Gives; gives-given; gives-composed; Gluing; gluing; _[_]ᴳ; face; on; under; map)
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Functions Variables
open import Valued.Moves Variables
open import Valued.Joins Variables using (sides-startᵛ; same-terms)
open import Valued.Equivalences Variables decisions
open import Valued.Carrying Variables decisions

sides-endᵛ : {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} → s ≡ r [ pI ]I → Subᵛ (Γᵛ ▷Fᵛ r) (Γᵛ ▷Iᵛ ▷Fᵛ s)
sides-endᵛ {r = r} {s} c = _,Fᵛ_ {r = s} (pFᵛ {r = r} ,Iᵛ finish) (trans (cong (_[ pF ,I finish ]I) c) on-face)

sides-backᵛ : {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} → s ≡ r [ pI ]I → Subᵛ (Γᵛ ▷Fᵛ r ▷Iᵛ) (Γᵛ ▷Iᵛ ▷Fᵛ s)
sides-backᵛ {r = r} {s} c = _,Fᵛ_ {r = s} ((pFᵛ {r = r} ∘ᵛ pIᵛ) ,Iᵛ turned qI) (trans (cong (_[ (pF ∘ pI) ,I turned qI ]I) c) (cong (_[ pI ]I) on-face))

-- Gluings of types with their values
data Sourceᵛ (Γ : Conᵛ) (i : Nat) : Setω where
  givenᵛ : (r : Int ⌊ Γ ⌋) (T : Kan (Γ ▷Fᵛ r) i) (B : Kan Γ i) → Tmᵛ (Γ ▷Fᵛ r) (type-of (Equivalenceᴷ T (B [ pFᵛ {r = r} ]ᴷᵛ))) → Sourceᵛ Γ i
  composedᵛ : (r : Int ⌊ Γ ⌋) {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (A : Kan (Γ ▷Iᵛ ▷Fᵛ s) i) (B : Kan Γ i) → B [ pFᵛ {r = r} ]ᴷᵛ ≡ω A [ sides-startᵛ {r = r} {s} c ]ᴷᵛ → Sourceᵛ Γ i

⌊_⌋ˣ : Sourceᵛ Γᵛ i → Source ⌊ Γᵛ ⌋ i
⌊ givenᵛ r T B e ⌋ˣ = given r ⌊ type-of T ⌋ᵀ ⌊ type-of B ⌋ᵀ ⌊ e ⌋ᵗ
⌊ composedᵛ r {s} c A B b ⌋ˣ = composed r {s} c ⌊ type-of A ⌋ᵀ ⌊ type-of B ⌋ᵀ (plain-kind b)

infixl 40 _[_]ˢᵛ
_[_]ˢᵛ : Sourceᵛ Γᵛ i → Subᵛ Δᵛ Γᵛ → Sourceᵛ Δᵛ i
givenᵛ r T B e [ σ ]ˢᵛ = givenᵛ (r [ ⌊ σ ⌋ˢ ]I) (T [ _↑Fᵛ {r = r} σ ]ᴷᵛ) (B [ σ ]ᴷᵛ) (e [ _↑Fᵛ {r = r} σ ]ᵛ refl)
composedᵛ r {s} c A B b [ σ ]ˢᵛ = composedᵛ (r [ ⌊ σ ⌋ˢ ]I) {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (A [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᴷᵛ) (B [ σ ]ᴷᵛ) (congω (_[ _↑Fᵛ {r = r} σ ]ᴷᵛ) b)

syn-ˢ[] : (x : Sourceᵛ Γᵛ i) (σ : Subᵛ Δᵛ Γᵛ) → ⌊ x [ σ ]ˢᵛ ⌋ˣ ≡ ⌊ x ⌋ˣ [ ⌊ σ ⌋ˢ ]ˢ
syn-ˢ[] (givenᵛ r T B e) σ = refl
syn-ˢ[] (composedᵛ r c A B b) σ = refl

[id]ˢᵛ : (x : Sourceᵛ Γᵛ i) → x [ idᵛ ]ˢᵛ ≡ω x
[id]ˢᵛ (givenᵛ r T B e) = refl
[id]ˢᵛ (composedᵛ r c A B b) = refl

[∘]ˢᵛ : (x : Sourceᵛ Γᵛ i) (σ : Subᵛ Δᵛ Γᵛ) (δ : Subᵛ Θᵛ Δᵛ) → x [ σ ]ˢᵛ [ δ ]ˢᵛ ≡ω x [ σ ∘ᵛ δ ]ˢᵛ
[∘]ˢᵛ (givenᵛ r T B e) σ δ = refl
[∘]ˢᵛ (composedᵛ r c A B b) σ δ = refl
{-# REWRITE syn-ˢ[] [id]ˢᵛ [∘]ˢᵛ #-}

back-mapᵛ : (r : Int ⌊ Γᵛ ⌋) {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (A : Kan (Γᵛ ▷Iᵛ ▷Fᵛ s) i) (B : Kan Γᵛ i) → B [ pFᵛ {r = r} ]ᴷᵛ ≡ω A [ sides-startᵛ {r = r} {s} c ]ᴷᵛ →
  Tmᵛ (Γᵛ ▷Fᵛ r) (Arrowᵛ (type-of A [ sides-endᵛ {r = r} {s} c ]ᵛᵀ) (type-of B [ pFᵛ {r = r} ]ᵛᵀ))
back-mapᵛ r {s} c A B b = along-mapᵛ (A [ sides-backᵛ {r = r} {s} c ]ᴷᵛ) {B [ pFᵛ {r = r} ]ᴷᵛ} b refl

data Givesᵛ {Γ : Conᵛ} {i : Nat} : Sourceᵛ Γ i → (r : Int ⌊ Γ ⌋) (T : Kan (Γ ▷Fᵛ r) i) (B : Kan Γ i) → Tmᵛ (Γ ▷Fᵛ r) (Arrowᵛ (type-of T) (type-of B [ pFᵛ {r = r} ]ᵛᵀ)) → Propω where
  gives-givenᵛ : ∀ {r T B e} → Givesᵛ (givenᵛ r T B e) r T B (map-ofᵛ T (B [ pFᵛ {r = r} ]ᴷᵛ) e)
  gives-composedᵛ : ∀ {r s} {c : s ≡ r [ pI ]I} {A B b} → Givesᵛ (composedᵛ r {s} c A B b) r (A [ sides-endᵛ {r = r} {s} c ]ᴷᵛ) B (back-mapᵛ r {s} c A B b)

plain-gives : ∀ {x : Sourceᵛ Γᵛ i} {r T B m} → Givesᵛ x r T B m → Gives ⌊ x ⌋ˣ r ⌊ type-of T ⌋ᵀ ⌊ type-of B ⌋ᵀ ⌊ m ⌋ᵗ
plain-gives gives-givenᵛ = gives-given
plain-gives gives-composedᵛ = gives-composed

gives[]ᵛ : ∀ {x : Sourceᵛ Γᵛ i} {r T B m} → Givesᵛ x r T B m → (σ : Subᵛ Δᵛ Γᵛ) → Givesᵛ (x [ σ ]ˢᵛ) (r [ ⌊ σ ⌋ˢ ]I) (T [ _↑Fᵛ {r = r} σ ]ᴷᵛ) (B [ σ ]ᴷᵛ) (m [ _↑Fᵛ {r = r} σ ]ᵛ refl)
gives[]ᵛ gives-givenᵛ σ = gives-givenᵛ
gives[]ᵛ gives-composedᵛ σ = gives-composedᵛ

record Gluingᵛ (Γ : Conᵛ) (i : Nat) : Setω where
  constructor gluingᵛ
  field
    sourceᵛ : Sourceᵛ Γ i
    faceᵛ : Int ⌊ Γ ⌋
    topᵛ : Kan (Γ ▷Fᵛ faceᵛ) i
    belowᵛ : Kan Γ i
    mapᵛ : Tmᵛ (Γ ▷Fᵛ faceᵛ) (Arrowᵛ (type-of topᵛ) (type-of belowᵛ [ pFᵛ {r = faceᵛ} ]ᵛᵀ))
    givesᵛ : Givesᵛ sourceᵛ faceᵛ topᵛ belowᵛ mapᵛ
open Gluingᵛ public

⌊_⌋ᴳ : Gluingᵛ Γᵛ i → Gluing ⌊ Γᵛ ⌋ i
⌊ g ⌋ᴳ = gluing ⌊ sourceᵛ g ⌋ˣ (faceᵛ g) ⌊ type-of (topᵛ g) ⌋ᵀ ⌊ type-of (belowᵛ g) ⌋ᵀ ⌊ mapᵛ g ⌋ᵗ (plain-gives (givesᵛ g))

infixl 40 _[_]ᴳᵛ
_[_]ᴳᵛ : Gluingᵛ Γᵛ i → Subᵛ Δᵛ Γᵛ → Gluingᵛ Δᵛ i
g [ σ ]ᴳᵛ = gluingᵛ (sourceᵛ g [ σ ]ˢᵛ) (faceᵛ g [ ⌊ σ ⌋ˢ ]I) (topᵛ g [ _↑Fᵛ {r = faceᵛ g} σ ]ᴷᵛ) (belowᵛ g [ σ ]ᴷᵛ) (mapᵛ g [ _↑Fᵛ {r = faceᵛ g} σ ]ᵛ refl) (gives[]ᵛ (givesᵛ g) σ)

given-byᵛ : (r : Int ⌊ Γᵛ ⌋) (T : Kan (Γᵛ ▷Fᵛ r) i) (B : Kan Γᵛ i) → Tmᵛ (Γᵛ ▷Fᵛ r) (type-of (Equivalenceᴷ T (B [ pFᵛ {r = r} ]ᴷᵛ))) → Gluingᵛ Γᵛ i
given-byᵛ r T B e = gluingᵛ (givenᵛ r T B e) r T B (map-ofᵛ T (B [ pFᵛ {r = r} ]ᴷᵛ) e) gives-givenᵛ

composed-byᵛ : (r : Int ⌊ Γᵛ ⌋) {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (A : Kan (Γᵛ ▷Iᵛ ▷Fᵛ s) i) (B : Kan Γᵛ i) → B [ pFᵛ {r = r} ]ᴷᵛ ≡ω A [ sides-startᵛ {r = r} {s} c ]ᴷᵛ → Gluingᵛ Γᵛ i
composed-byᵛ r {s} c A B b = gluingᵛ (composedᵛ r {s} c A B b) r (A [ sides-endᵛ {r = r} {s} c ]ᴷᵛ) B (back-mapᵛ r {s} c A B b) gives-composedᵛ
