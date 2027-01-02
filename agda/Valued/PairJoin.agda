import Cubes.Decisions

module Valued.PairJoin (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Pairs
open import Syntax.Kan
import Terms.JoinedPairs
open import Syntax.PairOperations
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Pairs Variables
open import Valued.Moves Variables
open import Valued.Joins Variables
open import Valued.Families Variables
open import Valued.PairFamilies Variables
open import Valued.Along Variables decisions using (module Alongᵛ)
open import Valued.Fill Variables decisions using (module Fillᵛ; syn-fill; fill-moved)
open import Valued.JoinedPairs Variables decisions

module _ {Γ : Conᵛ} {i : Nat} (F : Familyᵛ Γ i) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I)
    (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (Pairsᵛ F [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (Pairsᵛ F)) (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) where
  module Here = Pair-sidesᵛ F {r} {s} c u a b
  module Plain = Terms.JoinedPairs.Pair-sides (plain-family F) {r} {s} c ⌊ u ⌋ᵗ ⌊ a ⌋ᵗ (same-terms b)
  open Here using (A; B; fronts; front; joined-pairs; fill-sides; module Following)
  open Fillᵛ (domᵛ F) {r} {s} c fronts (front idᵛ a) Here.fronts-meet using (fill; fill-start)

  -- The way of the first parts can be replaced by an equal one.
  opaque
    unfolding Alongᵛ.composed

    syn-following : (w : Tmᵛ (Γ ▷Iᵛ) (A [ pIᵛ ]ᵛᵀ)) (on : w [ pFᵛ {r = s} ]ᵛ refl ≡ω fronts) (begins : w [ ⟨ start ⟩Iᵛ ]ᵛ refl ≡ω front idᵛ a) {w' : Tm (⌊ Γ ⌋ ▷I) (⌊ A ⌋ᵀ [ pI ]T)} → ⌊ w ⌋ᵗ ≡ w' →
      (on' : w' [ pF {r = s} ] refl ≡ Plain.fronts) (begins' : w' [ ⟨ start ⟩I ] refl ≡ Plain.front id ⌊ a ⌋ᵗ) → ⌊ Following.joined w on begins ⌋ᵗ ≡ Plain.Following.joined w' on' begins'
    syn-following w on begins refl on' begins' = refl

  syn-pairs : ⌊ joined-pairs ⌋ᵗ ≡ Plain.joined-pairs
  syn-pairs = syn-following fill fill-sides fill-start {Plain.fill} same-way Plain.fill-sides Plain.fill-start
    where
    same-way : ⌊ fill ⌋ᵗ ≡ Plain.fill
    same-way = syn-fill (domᵛ F) {r} {s} c fronts (front idᵛ a) Here.fronts-meet

  pairs-reached : (f : r ≡ finish) → joined-pairs ≡ω u [ sides-finishᵛ {r = r} {s} c f ]ᵛ refl
  pairs-reached f = transω (same-pairᵛ {A = A} {B} first-part (congω (λ v → B [ ⟨ v ⟩ᵛ ]ᵛᵀ) first-part)
      (transω (Alongᵛ.composed-reached (codᵛ F [ line ]ᴷᵛ) {r} {s} c backs back backs-meet f) refl)) (pair-partsᵛ {A = A} {B} (u [ sides-finishᵛ {r = r} {s} c f ]ᵛ refl))
    where
    open Following fill fill-sides fill-start
    first-part : fill [ ⟨ finish ⟩Iᵛ ]ᵛ refl ≡ω part₁ᵛ {A = A} {B} (u [ sides-finishᵛ {r = r} {s} c f ]ᵛ refl) refl refl
    first-part = moved-terms (sides-finishᵛ {r = r} {s} c f) fill-sides

  module _ {Δ : Conᵛ} (σ : Subᵛ Δ Γ) where
    module After = Pair-sidesᵛ (F [ σ ]ᶠ) {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (a [ σ ]ᵛ refl) (moved-terms (_↑Fᵛ {r = r} σ) b)
    module After-way = Fillᵛ (domᵛ F [ σ ]ᴷᵛ) {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) After.fronts (After.front idᵛ (a [ σ ]ᵛ refl)) After.fronts-meet

    opaque
      unfolding Alongᵛ.composed

      following-moved : (w : Tmᵛ (Γ ▷Iᵛ) (A [ pIᵛ ]ᵛᵀ)) (on : w [ pFᵛ {r = s} ]ᵛ refl ≡ω fronts) (begins : w [ ⟨ start ⟩Iᵛ ]ᵛ refl ≡ω front idᵛ a)
        {w' : Tmᵛ (Δ ▷Iᵛ) (A [ σ ∘ᵛ pIᵛ ]ᵛᵀ)} → w [ σ ↑Iᵛ ]ᵛ refl ≡ω w' → (on' : w' [ pFᵛ {r = s [ ⌊ σ ⌋ˢ ↑I ]I} ]ᵛ refl ≡ω After.fronts) (begins' : w' [ ⟨ start ⟩Iᵛ ]ᵛ refl ≡ω After.front idᵛ (a [ σ ]ᵛ refl)) →
        Following.joined w on begins [ σ ]ᵛ refl ≡ω After.Following.joined w' on' begins'
      following-moved w on begins refl on' begins' = refl

    pairs-moved : joined-pairs [ σ ]ᵛ refl ≡ω After.joined-pairs
    pairs-moved = following-moved fill fill-sides fill-start (fill-moved (domᵛ F) {r} {s} c fronts (front idᵛ a) Here.fronts-meet σ) After.fill-sides After-way.fill-start

-- Composing pairs, known only by its laws
module _ {Γ : Conᵛ} {i : Nat} (F : Familyᵛ Γ i) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I)
    (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (Pairsᵛ F [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (Pairsᵛ F)) (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) where
  opaque
    joinᴾ : Tmᵛ Γ (Pairsᵛ F)
    joinᴾ = Pair-sidesᵛ.joined-pairs F {r} {s} c u a b

    joinᴾ-syn : (b' : ⌊ a ⌋ᵗ [ pF {r = r} ] refl ≡ ⌊ u ⌋ᵗ [ sides-start c ] refl) → ⌊ joinᴾ ⌋ᵗ ≡ comp {X = ⌊ Pairsᵛ F ⌋ᵀ} {A = ⌊ Pairsᵛ F ⌋ᵀ} {r} {s} c ⌊ u ⌋ᵗ ⌊ a ⌋ᵗ b' refl
    joinᴾ-syn b' = trans (syn-pairs F {r} {s} c u a b) (sym (comp-Σ (plain-family F) {r} {s} c ⌊ u ⌋ᵗ ⌊ a ⌋ᵗ b'))

    joinᴾ-reached : (f : r ≡ finish) → joinᴾ ≡ω u [ sides-finishᵛ {r = r} {s} c f ]ᵛ refl
    joinᴾ-reached f = pairs-reached F {r} {s} c u a b f

    joinᴾ-moved : {Δ : Conᵛ} (σ : Subᵛ Δ Γ) → joinᴾ [ σ ]ᵛ refl ≡ω
      Pair-sidesᵛ.joined-pairs (F [ σ ]ᶠ) {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (a [ σ ]ᵛ refl) (moved-terms (_↑Fᵛ {r = r} σ) b)
    joinᴾ-moved σ = pairs-moved F {r} {s} c u a b σ

    joinᴾ-is : joinᴾ ≡ω Pair-sidesᵛ.joined-pairs F {r} {s} c u a b
    joinᴾ-is = refl
