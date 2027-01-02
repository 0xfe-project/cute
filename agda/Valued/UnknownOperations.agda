import Cubes.Decisions

module Valued.UnknownOperations (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Regions Variables
open import Valued.Moves Variables
open import Valued.Joins Variables
open import Valued.Completed Variables
open import Valued.PartlyKnown Variables
open import Valued.UnknownTerms Variables

-- The unknown type in a context that stays in the region
type-there : (P : Partlyᵛ Γᵛ i) (τ : Subᵛ Δᵛ (Γᵛ ▷Rᵛ where-known P)) → type-of (known-there P) [ τ ]ᵛᵀ ≡ω Unknownᵛ (P [ pRᵛ {K = where-known P} ∘ᵛ τ ]ᴾᵛ)
type-there P τ = congω (_[ τ ]ᵛᵀ) (symω (Unknown-reachedᵛ (P [ pRᵛ {K = where-known P} ]ᴾᵛ) (in-region {K = where-known P})))

same-unknown : (P : Partlyᵛ Γᵛ i) {u u' : Tmᵛ (Γᵛ ▷Rᵛ where-known P) (type-of (known-there P))} → u ≡ω u' → unknown-term P u ≡ω unknown-term P u'
same-unknown P refl = refl

-- A term that is known in a region
module Complete-unknown (v : Variables) (P : Partlyᵛ Γᵛ i) (K : Regionᵛ Γᵛ) (u : Tmᵛ (Γᵛ ▷Rᵛ K) (Unknownᵛ (P [ pRᵛ {K = K} ]ᴾᵛ))) where
  private
    R = where-known P
    K' : Regionᵛ (Γᵛ ▷Rᵛ R)
    K' = K [ pRᵛ {K = R} ]ᴿ

  turned : Subᵛ (Γᵛ ▷Rᵛ R ▷Rᵛ K') (Γᵛ ▷Rᵛ K)
  turned = _,Rᵛ_ {K = K} (pRᵛ {K = R} ∘ᵛ pRᵛ {K = K'}) (in-region {K = K'})

  known-too : Tmᵛ (Γᵛ ▷Rᵛ R ▷Rᵛ K') (type-of (known-there P) [ pRᵛ {K = K'} ]ᵛᵀ)
  known-too = u [ turned ]ᵛ type-there P (pRᵛ {K = K'})

  there : Tmᵛ (Γᵛ ▷Rᵛ R) (type-of (known-there P))
  there = completeᵛ v (known-there P) K' known-too refl

  opaque
    completed : Tmᵛ Γᵛ (Unknownᵛ P)
    completed = unknown-term P there

    completed-is : completed ≡ω unknown-term P there
    completed-is = refl

    syn-completed : ⌊ completed ⌋ᵗ ≡ ⌊ u ⌋ᵗ
    syn-completed = refl

  completed-known : known-part P completed ≡ω there
  completed-known = transω (congω (known-part P) completed-is) (known-part-unknown P there)

  completed-reached : (f : Everywhere K) → completed ≡ω u [ _,Rᵛ_ {K = K} idᵛ f ]ᵛ refl
  completed-reached f = known-same P completed (u [ _,Rᵛ_ {K = K} idᵛ f ]ᵛ refl)
    (transω completed-known (complete-everywhere {v = v} {known-there P} {K'} {known-too} {d = refl} (everywhere-at {K = K} f (pRᵛ {K = R}))))

  completed-there : (f : Everywhere R) → completed [ idᵛ ]ᵛ symω (Unknown-reachedᵛ P f) ≡ω there [ _,Rᵛ_ {K = R} idᵛ f ]ᵛ refl
  completed-there f = transω (congω (λ x → x [ idᵛ ]ᵛ symω (Unknown-reachedᵛ P f)) completed-is) (unknown-term-reached P there f)

open Complete-unknown using (completed; completed-is; syn-completed; completed-reached; completed-there) public

completed-moved : (v : Variables) (P : Partlyᵛ Γᵛ i) (K : Regionᵛ Γᵛ) (u : Tmᵛ (Γᵛ ▷Rᵛ K) (Unknownᵛ (P [ pRᵛ {K = K} ]ᴾᵛ))) (σ : Subᵛ Δᵛ Γᵛ) →
  completed v P K u [ σ ]ᵛ refl ≡ω completed v (P [ σ ]ᴾᵛ) (K [ σ ]ᴿ) (u [ _↑Rᵛ {K = K} σ ]ᵛ refl)
completed-moved v P K u σ = transω (congω (λ x → x [ σ ]ᵛ refl) (completed-is v P K u)) (transω (unknown-term-moved P (Complete-unknown.there v P K u) σ)
  (transω (same-unknown (P [ σ ]ᴾᵛ) refl) (symω (completed-is v (P [ σ ]ᴾᵛ) (K [ σ ]ᴿ) (u [ _↑Rᵛ {K = K} σ ]ᵛ refl)))))

same-completing : (v : Variables) (P : Partlyᵛ Γᵛ i) (K : Regionᵛ Γᵛ) {u u' : Tmᵛ (Γᵛ ▷Rᵛ K) (Unknownᵛ (P [ pRᵛ {K = K} ]ᴾᵛ))} → u ≡ω u' → completed v P K u ≡ω completed v P K u'
same-completing v P K refl = refl

-- Sides and a base of an unknown type
module Join-unknown (P : Partlyᵛ Γᵛ i) {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) (Unknownᵛ (P [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᴾᵛ))) (a : Tmᵛ Γᵛ (Unknownᵛ P))
    (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) where
  private
    R = where-known P

  sides-there : Tmᵛ (Γᵛ ▷Rᵛ R ▷Iᵛ ▷Fᵛ s) (type-of (known-there P) [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)
  sides-there = u [ _↑Fᵛ {r = s} (pRᵛ {K = R} ↑Iᵛ) ]ᵛ type-there P (pIᵛ ∘ᵛ pFᵛ {r = s})

  base-there : Tmᵛ (Γᵛ ▷Rᵛ R) (type-of (known-there P))
  base-there = known-part P a

  meet-there : Starts (known-there P) {r} {s} c sides-there base-there
  meet-there = congω (λ w → w [ idᵛ ]ᵛ type-there P (pFᵛ {r = r})) (moved-terms (_↑Fᵛ {r = r} (pRᵛ {K = R})) b)

  there : Tmᵛ (Γᵛ ▷Rᵛ R) (type-of (known-there P))
  there = compᵛ (known-there P) {r} {s} c sides-there base-there meet-there refl

  opaque
    joined : Tmᵛ Γᵛ (Unknownᵛ P)
    joined = unknown-term P there

    joined-is : joined ≡ω unknown-term P there
    joined-is = refl

    syn-joined : ⌊ joined ⌋ᵗ ≡ comp {A = whole P} {r} {s} c ⌊ u ⌋ᵗ ⌊ a ⌋ᵗ (same-terms b) refl
    syn-joined = refl

  joined-reached : (f : r ≡ finish) → joined ≡ω u [ sides-finishᵛ {r = r} {s} c f ]ᵛ refl
  joined-reached f = known-same P joined (u [ sides-finishᵛ {r = r} {s} c f ]ᵛ refl)
    (transω (congω (known-part P) joined-is) (transω (known-part-unknown P there) (comp-reachedᵛ {A = known-there P} {r} {s} {c} {sides-there} {base-there} {meet-there} {e = refl} f)))

  joined-there : (f : Everywhere R) → joined [ idᵛ ]ᵛ symω (Unknown-reachedᵛ P f) ≡ω there [ _,Rᵛ_ {K = R} idᵛ f ]ᵛ refl
  joined-there f = transω (congω (λ x → x [ idᵛ ]ᵛ symω (Unknown-reachedᵛ P f)) joined-is) (unknown-term-reached P there f)

joined-moved : (P : Partlyᵛ Γᵛ i) {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) (Unknownᵛ (P [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᴾᵛ))) (a : Tmᵛ Γᵛ (Unknownᵛ P))
  (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) (σ : Subᵛ Δᵛ Γᵛ) (b' : _) → Join-unknown.joined P {r} {s} c u a b [ σ ]ᵛ refl ≡ω
  Join-unknown.joined (P [ σ ]ᴾᵛ) {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (a [ σ ]ᵛ refl) b'
joined-moved P {r} {s} c u a b σ b' = transω (congω (λ x → x [ σ ]ᵛ refl) (J.joined-is)) (transω (unknown-term-moved P J.there σ)
  (transω (same-unknown (P [ σ ]ᴾᵛ) refl) (symω J'.joined-is)))
  where
  module J = Join-unknown P {r} {s} c u a b
  module J' = Join-unknown (P [ σ ]ᴾᵛ) {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (a [ σ ]ᵛ refl) b'
