import Cubes.Decisions

module Valued.GluedCompleted (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Terms.Gluing using (Gluing; face; on; under; _[_]ᴳ)
open import Syntax.Glued
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Regions Variables
open import Valued.PartialTerms Variables decisions
open import Valued.Cubes Variables using (yoᵛ)
open import Valued.Moves Variables
open import Valued.Completed Variables
open import Valued.Gluings Variables decisions
open import Valued.GluedType Variables decisions
open import Valued.Glue Variables decisions
open import Valued.GluedTerms Variables decisions
open import Valued.GluedWhole Variables decisions
open import Valued.GluedSides Variables decisions
open import Valued.GluedJoin Variables decisions using (same-glue; same-glueᵛ)

-- A term of a glued type that is known in the region K is glued from a term above and one below,
-- where the one below is known in K and on the face of the gluing.
module Complete-glued (v : Variables) {Γ : Conᵛ} {i : Nat} (g : Gluingᵛ Γ i) (K : Regionᵛ Γ) (u : Tmᵛ (Γ ▷Rᵛ K) (Gluedᵛ (g [ pRᵛ {K = K} ]ᴳᵛ))) where
  private
    o = faceᵛ g
    K' : Regionᵛ (Γ ▷Fᵛ o)
    K' = K [ pFᵛ {r = o} ]ᴿ

  above-type : type-of (topᵛ g) [ pRᵛ {K = K'} ]ᵛᵀ ≡ω Gluedᵛ (g [ pFᵛ {r = o} ∘ᵛ pRᵛ {K = K'} ]ᴳᵛ)
  above-type = symω (congω (_[ pRᵛ {K = K'} ]ᵛᵀ) (Glued-onᵛ g))

  above-known : Tmᵛ (Γ ▷Fᵛ o ▷Rᵛ K') (type-of (topᵛ g) [ pRᵛ {K = K'} ]ᵛᵀ)
  above-known = u [ _,Rᵛ_ {K = K} (pFᵛ {r = o} ∘ᵛ pRᵛ {K = K'}) (in-region {K = K'}) ]ᵛ above-type

  above : Tmᵛ (Γ ▷Fᵛ o) (type-of (topᵛ g))
  above = completeᵛ v (topᵛ g) K' above-known refl

  above-at : ∀ {Δ} (σ : Subᵛ Δ Γ) (a : Everywhere (K [ σ ]ᴿ)) (b : o [ ⌊ σ ⌋ˢ ]I ≡ finish) → above [ _,Fᵛ_ {r = o} σ b ]ᵛ refl ≡ω at-topᵛ (g [ σ ]ᴳᵛ) b (u [ _,Rᵛ_ {K = K} σ a ]ᵛ refl)
  above-at σ a b = completed-at {v = v} {topᵛ g} {K'} {above-known} (_,Fᵛ_ {r = o} σ b) a

  below-known : Tmᵛ (Γ ▷Rᵛ K) (type-of (belowᵛ g) [ pRᵛ {K = K} ]ᵛᵀ)
  below-known = unglueᵛ (g [ pRᵛ {K = K} ]ᴳᵛ) u refl

  from-above : Tmᵛ (Γ ▷Fᵛ o) (type-of (belowᵛ g) [ pFᵛ {r = o} ]ᵛᵀ)
  from-above = mapped g idᵛ above

  module On-o = On-face (type-of (belowᵛ g)) o ⌊ below-known ⌋ᵗ from-above (unglue-reached ⌊ g ⌋ᴳ ⌊ u ⌋ᵗ)

  agree : ∀ Ψ (σ : Subᵛ (yoᵛ Ψ) Γ) (a : Everywhere (K [ σ ]ᴿ)) (b : Everywhere (faceᴿ o [ σ ]ᴿ)) → below-known [ _,Rᵛ_ {K = K} σ a ]ᵛ refl ≡ω On-o.on-region [ _,Rᵛ_ {K = faceᴿ o} σ b ]ᵛ refl
  agree Ψ σ a b = symω (transω (On-o.on-region-at σ b)
    (transω (congω (mapped g (_,Fᵛ_ {r = o} σ (face-reached b))) (above-at σ a (face-reached b))) (unglue-topᵛ (g [ σ ]ᴳᵛ) (face-reached b) (u [ _,Rᵛ_ {K = K} σ a ]ᵛ refl))))

  module Known = Both (type-of (belowᵛ g)) K (faceᴿ o) below-known On-o.on-region On-o.syn-on-region agree

  below : Tmᵛ Γ (type-of (belowᵛ g))
  below = completeᵛ v (belowᵛ g) (K ∪ᴿ faceᴿ o) Known.both-terms refl

  below-at : ∀ {Δ} (σ : Subᵛ Δ Γ) (h : Everywhere (K [ σ ]ᴿ ∪ᴿ faceᴿ o [ σ ]ᴿ)) → below [ σ ]ᵛ refl ≡ω Known.both-terms [ _,Rᵛ_ {K = K ∪ᴿ faceᴿ o} σ h ]ᵛ refl
  below-at σ h = completed-at {v = v} {belowᵛ g} {K ∪ᴿ faceᴿ o} {Known.both-terms} σ h

  fits : Fitsᵛ g above below
  fits = symω (transω (below-at (pFᵛ {r = o}) on-second) (transω (Known.both-second (pFᵛ {r = o}) on-second (face-everywhere on-face)) (On-o.on-region-over (pFᵛ {r = o}) on-face)))
    where
    on-second : Everywhere (K [ pFᵛ {r = o} ]ᴿ ∪ᴿ faceᴿ (o [ pF {r = o} ]I))
    on-second = everywhere-second {K = K [ pFᵛ {r = o} ]ᴿ} {faceᴿ (o [ pF {r = o} ]I)} (face-everywhere on-face)

  opaque
    completed : Tmᵛ Γ (Gluedᵛ g)
    completed = glueᵛ g above below fits refl

    completed-is : completed ≡ω glueᵛ g above below fits refl
    completed-is = refl

  completed-reached : (f : Everywhere K) → completed ≡ω u [ _,Rᵛ_ {K = K} idᵛ f ]ᵛ refl
  completed-reached f = transω completed-is (transω (same-glueᵛ {g = g} above-same below-same fits (unglue-reachedᵛ g there)) (glue-unglueᵛ g there))
    where
    there : Tmᵛ Γ (Gluedᵛ g)
    there = u [ _,Rᵛ_ {K = K} idᵛ f ]ᵛ refl
    above-same : above ≡ω on-the-faceᵛ g there
    above-same = complete-everywhere {v = v} {topᵛ g} {K'} {above-known} {d = refl} (everywhere-at {K = K} f (pFᵛ {r = o}))
    all : Everywhere (K ∪ᴿ faceᴿ o)
    all = everywhere-first {K = K} {faceᴿ o} f
    below-same : below ≡ω unglueᵛ g there refl
    below-same = transω (below-at idᵛ all) (Known.both-first idᵛ all f)

  opaque
    unfolding completed

    syn-completed : ⌊ completed ⌋ᵗ ≡ ⌊ u ⌋ᵗ
    syn-completed = trans (same-glue {g = ⌊ g ⌋ᴳ} refl Known.syn-both _ (unglue-reached ⌊ g ⌋ᴳ ⌊ u ⌋ᵗ)) (glue-unglue ⌊ g ⌋ᴳ ⌊ u ⌋ᵗ)

  -- Where the face of the gluing is reached, it is completed in the type given there.
  completed-on-top : (f : o ≡ finish) → at-topᵛ g f completed ≡ω above [ _,Fᵛ_ {r = o} idᵛ f ]ᵛ refl
  completed-on-top f = transω (congω (at-topᵛ g f) completed-is) (glue-reachedᵛ g above below fits f)

open Complete-glued using (completed; completed-is)

completed-moved : (v : Variables) (g : Gluingᵛ Γᵛ i) (K : Regionᵛ Γᵛ) (u : Tmᵛ (Γᵛ ▷Rᵛ K) (Gluedᵛ (g [ pRᵛ {K = K} ]ᴳᵛ))) (σ : Subᵛ Δᵛ Γᵛ) →
  completed v g K u [ σ ]ᵛ refl ≡ω completed v (g [ σ ]ᴳᵛ) (K [ σ ]ᴿ) (u [ _↑Rᵛ {K = K} σ ]ᵛ refl)
completed-moved v g K u σ = transω (congω (λ x → x [ σ ]ᵛ refl) (completed-is v g K u)) (transω (same-glueᵛ {g = g [ σ ]ᴳᵛ} refl below-moved (moved-fits g {Here.above} {Here.below} Here.fits σ) There.fits)
  (symω (completed-is v (g [ σ ]ᴳᵛ) (K [ σ ]ᴿ) (u [ _↑Rᵛ {K = K} σ ]ᵛ refl))))
  where
  module Here = Complete-glued v g K u
  module There = Complete-glued v (g [ σ ]ᴳᵛ) (K [ σ ]ᴿ) (u [ _↑Rᵛ {K = K} σ ]ᵛ refl)
  known-moved : Here.Known.both-terms [ _↑Rᵛ {K = K ∪ᴿ faceᴿ (faceᵛ g)} σ ]ᵛ refl ≡ω There.Known.both-terms
  known-moved = Both-moved.both-moved (type-of (belowᵛ g)) K (faceᴿ (faceᵛ g)) Here.below-known Here.On-o.on-region Here.On-o.syn-on-region Here.agree σ
    There.On-o.on-region There.On-o.syn-on-region There.agree
    (On-face-moved.on-region-moved (type-of (belowᵛ g)) (faceᵛ g) ⌊ Here.below-known ⌋ᵗ Here.from-above (unglue-reached ⌊ g ⌋ᴳ ⌊ u ⌋ᵗ) σ There.from-above (unglue-reached ⌊ g [ σ ]ᴳᵛ ⌋ᴳ ⌊ u [ _↑Rᵛ {K = K} σ ]ᵛ refl ⌋ᵗ) refl)
  below-moved : Here.below [ σ ]ᵛ refl ≡ω There.below
  below-moved = same-completed {v = v} {belowᵛ g [ σ ]ᴷᵛ} {K [ σ ]ᴿ ∪ᴿ faceᴿ (faceᵛ g [ ⌊ σ ⌋ˢ ]I)} {d = refl} known-moved

from-top : (g : Gluingᵛ Γᵛ i) (w : faceᵛ g ≡ finish) {x : Tmᵛ Γᵛ (Gluedᵛ g)} {y : Tmᵛ Γᵛ (type-of (topᵛ g) [ _,Fᵛ_ {r = faceᵛ g} idᵛ w ]ᵛᵀ)} → at-topᵛ g w x ≡ω y → x ≡ω y [ idᵛ ]ᵛ Glued-reachedᵛ g w
from-top g w refl = refl

-- Where the face is reached, completing is done in the type given there.
module _ (v : Variables) {Γ : Conᵛ} {i : Nat} (g : Gluingᵛ Γ i) (w : faceᵛ g ≡ finish) (K : Regionᵛ Γ) (u : Tmᵛ (Γ ▷Rᵛ K) (Gluedᵛ (g [ pRᵛ {K = K} ]ᴳᵛ))) where
  private
    module C = Complete-glued v g K u
    T : Kan Γ i
    T = topᵛ g [ _,Fᵛ_ {r = faceᵛ g} idᵛ w ]ᴷᵛ

  value-there : Tmᵛ (Γ ▷Rᵛ K) (type-of T [ pRᵛ {K = K} ]ᵛᵀ)
  value-there = u [ idᵛ ]ᵛ congω (_[ pRᵛ {K = K} ]ᵛᵀ) (symω (Glued-reachedᵛ g w))

  completed-there : C.completed ≡ω completeᵛ v T K value-there (Glued-reachedᵛ g w)
  completed-there = from-top g w (C.completed-on-top w)
