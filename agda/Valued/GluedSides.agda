import Cubes.Decisions

module Valued.GluedSides (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables
open import Valued.Fill Variables decisions
open import Valued.TwoFaces Variables decisions
open import Valued.Equivalences Variables decisions
open import Valued.Gluings Variables decisions hiding (gluingᵛ)
open import Valued.GluedType Variables decisions
open import Valued.Glue Variables decisions
open import Valued.GluedTerms Variables decisions
open import Valued.GluedWhole Variables decisions

at-topᵛ : (g : Gluingᵛ Γᵛ i) (f : faceᵛ g ≡ finish) → Tmᵛ Γᵛ (Gluedᵛ g) → Tmᵛ Γᵛ (type-of (topᵛ g) [ _,Fᵛ_ {r = faceᵛ g} idᵛ f ]ᵛᵀ)
at-topᵛ g f t = t [ idᵛ ]ᵛ symω (Glued-reachedᵛ g f)

mapped : (g : Gluingᵛ Γᵛ i) (σ : Subᵛ Δᵛ (Γᵛ ▷Fᵛ faceᵛ g)) → Tmᵛ Δᵛ (type-of (topᵛ g) [ σ ]ᵛᵀ) → Tmᵛ Δᵛ (type-of (belowᵛ g) [ pFᵛ {r = faceᵛ g} ∘ᵛ σ ]ᵛᵀ)
mapped g σ t = callᵛ {T = type-of (topᵛ g) [ σ ]ᵛᵀ} {type-of (belowᵛ g) [ pFᵛ {r = faceᵛ g} ∘ᵛ σ ]ᵛᵀ} (mapᵛ g [ σ ]ᵛ refl) t

unglue-topᵛ : (g : Gluingᵛ Γᵛ i) (f : faceᵛ g ≡ finish) (t : Tmᵛ Γᵛ (Gluedᵛ g)) → mapped g (_,Fᵛ_ {r = faceᵛ g} idᵛ f) (at-topᵛ g f t) ≡ω unglueᵛ g t refl
unglue-topᵛ g f t = moved-terms (_,Fᵛ_ {r = faceᵛ g} idᵛ f) (unglue-reachedᵛ g t)

module Glued-sidesᵛ {Γ : Conᵛ} {i : Nat} (g : Gluingᵛ Γ i) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (Gluedᵛ g [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (Gluedᵛ g))
    (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) where
  o : Int ⌊ Γ ⌋
  o = faceᵛ g

  top-line : s [ pF {r = o} ↑I ]I ≡ r [ pF ]I [ pI ]I
  top-line = cong (_[ pF {r = o} ↑I ]I) c

  top-sides : Tmᵛ (Γ ▷Fᵛ o ▷Iᵛ ▷Fᵛ s [ pF ↑I ]I) (type-of (topᵛ g) [ pIᵛ ∘ᵛ pFᵛ {r = s [ pF ↑I ]I} ]ᵛᵀ)
  top-sides = u [ _↑Fᵛ {r = s} (pFᵛ {r = o} ↑Iᵛ) ]ᵛ symω (congω (_[ pIᵛ ∘ᵛ pFᵛ {r = s [ pF ↑I ]I} ]ᵛᵀ) (Glued-onᵛ g))

  top-base : Tmᵛ (Γ ▷Fᵛ o) (type-of (topᵛ g))
  top-base = on-the-faceᵛ g a

  top-start : Starts (topᵛ g) {r [ pF ]I} {s [ pF ↑I ]I} top-line top-sides top-base
  top-start = seen b
    where
    seen : {x y : Tmᵛ (Γ ▷Fᵛ r) (Gluedᵛ g [ pFᵛ {r = r} ]ᵛᵀ)} → x ≡ω y → x [ _↑Fᵛ {r = r} (pFᵛ {r = o}) ]ᵛ symω (congω (_[ pFᵛ {r = r [ pF ]I} ]ᵛᵀ) (Glued-onᵛ g)) ≡ω y [ _↑Fᵛ {r = r} (pFᵛ {r = o}) ]ᵛ symω (congω (_[ pFᵛ {r = r [ pF ]I} ]ᵛᵀ) (Glued-onᵛ g))
    seen refl = refl

  way : Tmᵛ (Γ ▷Fᵛ o ▷Iᵛ) (type-of (topᵛ g) [ pIᵛ ]ᵛᵀ)
  way = Fillᵛ.fill (topᵛ g) {r [ pF ]I} {s [ pF ↑I ]I} top-line top-sides top-base top-start

  below-sides : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (type-of (belowᵛ g) [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)
  below-sides = unglueᵛ (g [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᴳᵛ) u refl

  below-way : Tmᵛ (Γ ▷Fᵛ o ▷Iᵛ) (type-of (belowᵛ g) [ pFᵛ {r = o} ∘ᵛ pIᵛ ]ᵛᵀ)
  below-way = mapped g pIᵛ way

  below-base : Tmᵛ Γ (type-of (belowᵛ g))
  below-base = unglueᵛ g a refl

  below-problem : Problemᵛ (belowᵛ g) {r} {s} c o below-sides below-way below-base
  below-problem = problemᵛ (congω (λ v → unglueᵛ (g [ pFᵛ {r = r} ]ᴳᵛ) v refl) b)
    (transω (symω (unglue-reachedᵛ g a)) (congω (mapped g idᵛ) (symω (Fillᵛ.fill-start (topᵛ g) {r [ pF ]I} {s [ pF ↑I ]I} top-line top-sides top-base top-start))))
    λ σ f h → transω (symω (unglue-topᵛ (g [ pIᵛ ∘ᵛ σ ]ᴳᵛ) h (u [ _,Fᵛ_ {r = s} σ f ]ᵛ refl)))
      (congω (mapped g (_,Fᵛ_ {r = o} (pIᵛ ∘ᵛ σ) h)) (symω (Fillᵛ.fill-on (topᵛ g) {r [ pF ]I} {s [ pF ↑I ]I} top-line top-sides top-base top-start (_,Fᵛ_ {r = o} (pIᵛ ∘ᵛ σ) h ,Iᵛ (qI [ ⌊ σ ⌋ˢ ]I)) (trans (sym (cong (_[ ⌊ σ ⌋ˢ ]I) c)) f))))

  below : Tmᵛ Γ (type-of (belowᵛ g))
  below = comp₂ᵛ (belowᵛ g) {r} {s} c o below-sides below-way below-base below-problem

  -- The element on the face fits the one below.
  top : Tmᵛ (Γ ▷Fᵛ o) (type-of (topᵛ g))
  top = way [ ⟨ finish ⟩Iᵛ ]ᵛ refl

  fits : Fitsᵛ g top below
  fits = symω (comp₂-second (belowᵛ g) {r} {s} c o below-sides below-way below-base below-problem (pFᵛ {r = o}) on-face)

  joined : Tmᵛ Γ (Gluedᵛ g)
  joined = glueᵛ g top below fits refl
