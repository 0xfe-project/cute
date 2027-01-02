import Cubes.Decisions

module Valued.GluedJoin (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Terms.Gluing using (Gluing; face; on; under; map; _[_]ᴳ)
open import Syntax.Glued
open import Terms.TwoFaces using (Problem; comp₂)
import Terms.Fill
import Terms.Equivalences
import Terms.FillEnd
import Syntax.GluedCompositions
open Syntax.GluedCompositions using (comp-Glued)
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables
open import Valued.Fill Variables decisions using (module Fillᵛ; syn-fill; fill-moved)
open import Valued.FillEnd Variables decisions
open import Valued.TwoFaces Variables decisions
open import Valued.Gluings Variables decisions
open import Valued.GluedType Variables decisions
open import Valued.Glue Variables decisions
open import Valued.GluedTerms Variables decisions
open import Valued.GluedWhole Variables decisions
open import Valued.GluedSides Variables decisions

same-glue : {g : Gluing Γ i} {t t' : Tm (Γ ▷F face g) (on g)} {b b' : Tm Γ (under g)} → t ≡ t' → b ≡ b' → (h : Fits g t b) (h' : Fits g t' b') → glue {g = g} t b h refl ≡ glue {g = g} t' b' h' refl
same-glue refl refl h h' = refl

same-glueᵛ : {g : Gluingᵛ Γᵛ i} {t t' : Tmᵛ (Γᵛ ▷Fᵛ faceᵛ g) (type-of (topᵛ g))} {b b' : Tmᵛ Γᵛ (type-of (belowᵛ g))} → t ≡ω t' → b ≡ω b' → (h : Fitsᵛ g t b) (h' : Fitsᵛ g t' b') → glueᵛ g t b h refl ≡ω glueᵛ g t' b' h' refl
same-glueᵛ refl refl h h' = refl

-- A composition in a type that is equal to another one
comp-seen : {A B : Ty Γ i} (E : A ≡ B) {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)) (a : Tm Γ A) (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl)
  (b' : a [ id ] sym E [ pF {r = r} ] refl ≡ u [ id ] sym (cong (_[ pI ∘ pF ]T) E) [ sides-start c ] refl) →
  comp {A = A} {r} {s} c u a b (sym E) ≡ comp {A = B} {r} {s} c (u [ id ] sym (cong (_[ pI ∘ pF ]T) E)) (a [ id ] sym E) b' refl
comp-seen refl c u a b b' = refl

module _ {Γ : Conᵛ} {i : Nat} (g : Gluingᵛ Γ i) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (Gluedᵛ g [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (Gluedᵛ g))
    (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) where
  open Glued-sidesᵛ g {r} {s} c u a b
  private module Plain = Syntax.GluedCompositions.Glued-sides ⌊ g ⌋ᴳ {r} {s} c ⌊ u ⌋ᵗ ⌊ a ⌋ᵗ (same-terms b)

  syn-way : ⌊ way ⌋ᵗ ≡ Plain.way
  syn-way = syn-fill (topᵛ g) {r [ pF ]I} {s [ pF ↑I ]I} top-line top-sides top-base top-start

  syn-below : ⌊ below ⌋ᵗ ≡ Plain.below
  syn-below = trans (syn-comp₂ (belowᵛ g) {r} {s} c o below-sides below-way below-base below-problem (changed syn-way Plain.below-problem)) (with-way syn-way Plain.below-problem)
    where
    problem-for : Tm (⌊ Γ ⌋ ▷F o ▷I) (on ⌊ g ⌋ᴳ [ pI ]T) → Prop
    problem-for w = Problem (under ⌊ g ⌋ᴳ) {r} {s} c o Plain.below-sides (Terms.Equivalences.call (map ⌊ g ⌋ᴳ [ pI ] refl) w) Plain.below-base
    changed : ∀ {w w'} → w ≡ w' → problem-for w' → problem-for w
    changed refl p = p
    with-way : ∀ {w w'} (e : w ≡ w') (p : problem-for w') → comp₂ (under ⌊ g ⌋ᴳ) {r} {s} c o Plain.below-sides (Terms.Equivalences.call (map ⌊ g ⌋ᴳ [ pI ] refl) w) Plain.below-base (changed e p) ≡
      comp₂ (under ⌊ g ⌋ᴳ) {r} {s} c o Plain.below-sides (Terms.Equivalences.call (map ⌊ g ⌋ᴳ [ pI ] refl) w') Plain.below-base p
    with-way refl p = refl

  joined-syn : (b' : ⌊ a ⌋ᵗ [ pF {r = r} ] refl ≡ ⌊ u ⌋ᵗ [ sides-start c ] refl) → ⌊ joined ⌋ᵗ ≡ comp {A = Glued ⌊ g ⌋ᴳ} {r} {s} c ⌊ u ⌋ᵗ ⌊ a ⌋ᵗ b' refl
  joined-syn b' = trans (same-glue {g = ⌊ g ⌋ᴳ} on-top (trans syn-below (sym (comp-Glued ⌊ g ⌋ᴳ {r} {s} c ⌊ u ⌋ᵗ ⌊ a ⌋ᵗ b'))) (syn-fits g {top} {below} fits) (unglue-reached ⌊ g ⌋ᴳ whole)) (glue-unglue ⌊ g ⌋ᴳ whole)
    where
    whole : Tm ⌊ Γ ⌋ (Glued ⌊ g ⌋ᴳ)
    whole = comp {A = Glued ⌊ g ⌋ᴳ} {r} {s} c ⌊ u ⌋ᵗ ⌊ a ⌋ᵗ b' refl
    on-top : ⌊ top ⌋ᵗ ≡ on-the-face ⌊ g ⌋ᴳ whole
    on-top = trans (cong (λ w → w [ ⟨ finish ⟩I ] refl) syn-way) (trans (Terms.FillEnd.fill-finish (on ⌊ g ⌋ᴳ) {r [ pF ]I} {s [ pF ↑I ]I} Plain.top-line Plain.top-sides Plain.top-base Plain.top-start)
      (sym (comp-seen (Glued-on ⌊ g ⌋ᴳ) {r [ pF ]I} {s [ pF ↑I ]I} Plain.top-line (⌊ u ⌋ᵗ [ (pF ↑I) ↑F ] refl) (⌊ a ⌋ᵗ [ pF ] refl) (cong (λ v → v [ pF ↑F ] refl) b') Plain.top-start)))

  -- Where the sides are, the composition is where they finish.
  joined-reached : (f : r ≡ finish) → joined ≡ω u [ sides-finishᵛ {r = r} {s} c f ]ᵛ refl
  joined-reached f = transω (same-glueᵛ {g = g} on-top (comp₂-first (belowᵛ g) {r} {s} c o below-sides below-way below-base below-problem idᵛ f) fits (unglue-reachedᵛ g end)) (glue-unglueᵛ g end)
    where
    end : Tmᵛ Γ (Gluedᵛ g)
    end = u [ sides-finishᵛ {r = r} {s} c f ]ᵛ refl
    on-top : top ≡ω on-the-faceᵛ g end
    on-top = Fillᵛ.fill-on (topᵛ g) {r [ pF ]I} {s [ pF ↑I ]I} top-line top-sides top-base top-start ⟨ finish ⟩Iᵛ (cong (_[ pF ]I) f)

  -- On the face, the composition is the one in the type given there.
  joined-top : (f : o ≡ finish) → at-topᵛ g f joined ≡ω top [ _,Fᵛ_ {r = o} idᵛ f ]ᵛ refl
  joined-top f = glue-reachedᵛ g top below fits f

  top-is : top ≡ω compᵛ (topᵛ g) {r [ pF ]I} {s [ pF ↑I ]I} top-line top-sides top-base top-start refl
  top-is = fill-finish (topᵛ g) {r [ pF ]I} {s [ pF ↑I ]I} top-line top-sides top-base top-start

  module _ {Δ : Conᵛ} (σ : Subᵛ Δ Γ) where
    private module After = Glued-sidesᵛ (g [ σ ]ᴳᵛ) {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (a [ σ ]ᵛ refl) (moved-terms (_↑Fᵛ {r = r} σ) b)

    way-moved : way [ _↑Fᵛ {r = o} σ ↑Iᵛ ]ᵛ refl ≡ω After.way
    way-moved = fill-moved (topᵛ g) {r [ pF ]I} {s [ pF ↑I ]I} top-line top-sides top-base top-start (_↑Fᵛ {r = o} σ)

    below-moved : below [ σ ]ᵛ refl ≡ω After.below
    below-moved = transω (comp₂-moved (belowᵛ g) {r} {s} c o below-sides below-way below-base below-problem σ (changed way-moved After.below-problem))
      (same-comp₂ (belowᵛ g [ σ ]ᴷᵛ) {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (o [ ⌊ σ ⌋ˢ ]I) refl (congω (mapped (g [ σ ]ᴳᵛ) pIᵛ) way-moved) refl (changed way-moved After.below-problem) After.below-problem)
      where
      problem-for : Tmᵛ (Δ ▷Fᵛ o [ ⌊ σ ⌋ˢ ]I ▷Iᵛ) (type-of (topᵛ g) [ _↑Fᵛ {r = o} σ ∘ᵛ pIᵛ ]ᵛᵀ) → Propω₁
      problem-for w = Problemᵛ (belowᵛ g [ σ ]ᴷᵛ) {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (o [ ⌊ σ ⌋ˢ ]I) After.below-sides (mapped (g [ σ ]ᴳᵛ) pIᵛ w) After.below-base
      changed : ∀ {w w'} → w ≡ω w' → problem-for w' → problem-for w
      changed refl p = p

    joined-moved : joined [ σ ]ᵛ refl ≡ω After.joined
    joined-moved = same-glueᵛ {g = g [ σ ]ᴳᵛ} (moved-terms ⟨ finish ⟩Iᵛ way-moved) below-moved (moved-fits g {top} {below} fits σ) After.fits
