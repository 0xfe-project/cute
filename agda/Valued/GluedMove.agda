import Cubes.Decisions

module Valued.GluedMove (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Agda.Primitive using (Propω)
open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
import Terms.GluedBack
open import Terms.GluedMove using (Fit; fit; module Moved)
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables using (same-terms; moved-terms)
open import Valued.Equivalences Variables decisions
open import Valued.Gluings Variables decisions
open import Valued.GluedType Variables decisions
open import Valued.GluedTerms Variables decisions
open import Valued.GluedWhole Variables decisions
open import Valued.GluedSides Variables decisions using (at-topᵛ)
open import Valued.Nearest Variables decisions
open import Valued.Agreeing Variables
open import Valued.GluedBack Variables decisions
open import Valued.GluedReturn Variables decisions

-- Elements on a further face of the face of a gluing
On-further : (h : Gluingᵛ Γᵛ i) → Int ⌊ Γᵛ ⌋ → Setω
On-further {Γᵛ = Γ} h r = Tmᵛ (Γ ▷Fᵛ faceᵛ h ▷Fᵛ r [ pF ]I) (type-of (topᵛ h) [ pFᵛ {r = r [ pF ]I} ]ᵛᵀ)

furtherᵛ : (h : Gluingᵛ Γᵛ i) (r : Int ⌊ Γᵛ ⌋) (σ : Subᵛ Δᵛ (Γᵛ ▷Fᵛ faceᵛ h)) → r [ pF ∘ ⌊ σ ⌋ˢ ]I ≡ finish → Subᵛ Δᵛ (Γᵛ ▷Fᵛ faceᵛ h ▷Fᵛ r [ pF ]I)
furtherᵛ h r σ a = _,Fᵛ_ {r = r [ pF ]I} σ a

moved-further : (h : Gluingᵛ Γᵛ i) (r : Int ⌊ Γᵛ ⌋) → On-further h r → (σ : Subᵛ Δᵛ Γᵛ) → On-further (h [ σ ]ᴳᵛ) (r [ ⌊ σ ⌋ˢ ]I)
moved-further h r u σ = u [ _↑Fᵛ {r = r [ pF ]I} (_↑Fᵛ {r = faceᵛ h} σ) ]ᵛ refl

image-further : (h : Gluingᵛ Γᵛ i) (r : Int ⌊ Γᵛ ⌋) → On-further h r → Tmᵛ (Γᵛ ▷Fᵛ faceᵛ h ▷Fᵛ r [ pF ]I) (type-of (belowᵛ h) [ pFᵛ {r = faceᵛ h} ∘ᵛ pFᵛ {r = r [ pF ]I} ]ᵛᵀ)
image-further h r u = callᵛ {T = type-of (topᵛ h) [ pFᵛ {r = r [ pF ]I} ]ᵛᵀ} {type-of (belowᵛ h) [ pFᵛ {r = faceᵛ h} ∘ᵛ pFᵛ {r = r [ pF ]I} ]ᵛᵀ} (mapᵛ h [ pFᵛ {r = r [ pF ]I} ]ᵛ refl) u

-- Two elements of the type on the face, known where r and where o is reached, whose image is the element y below
record Fitᵛ {Γ : Conᵛ} {i : Nat} (h : Gluingᵛ Γ i) (y : Tmᵛ Γ (type-of (belowᵛ h))) (r o : Int ⌊ Γ ⌋) (u : On-further h r) (v : On-further h o) : Propω₁ where
  constructor fitᵛ
  field
    first-image : image-further h r u ≡ω y [ pFᵛ {r = faceᵛ h} ∘ᵛ pFᵛ {r = r [ pF ]I} ]ᵛ refl
    second-image : image-further h o v ≡ω y [ pFᵛ {r = faceᵛ h} ∘ᵛ pFᵛ {r = o [ pF ]I} ]ᵛ refl
    agreed : Agreeingᵛ (type-of (topᵛ h)) (r [ pF ]I) (o [ pF ]I) u v

moved-fit : {h : Gluingᵛ Γᵛ i} {y : Tmᵛ Γᵛ (type-of (belowᵛ h))} {r o : Int ⌊ Γᵛ ⌋} {u : On-further h r} {v : On-further h o} → Fitᵛ h y r o u v → (σ : Subᵛ Δᵛ Γᵛ) →
  Fitᵛ (h [ σ ]ᴳᵛ) (y [ σ ]ᵛ refl) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) (moved-further h r u σ) (moved-further h o v σ)
moved-fit {h = h} {r = r} {o} w σ = fitᵛ (moved-terms (_↑Fᵛ {r = r [ pF ]I} (_↑Fᵛ {r = faceᵛ h} σ)) (Fitᵛ.first-image w)) (moved-terms (_↑Fᵛ {r = o [ pF ]I} (_↑Fᵛ {r = faceᵛ h} σ)) (Fitᵛ.second-image w))
  (moved-agreeing (Fitᵛ.agreed w) (_↑Fᵛ {r = faceᵛ h} σ))
-- The element of a glued type that is made of y, once the elements known on the face are extended to the whole face
module Movedᵛ {Γ : Conᵛ} {i : Nat} (h : Gluingᵛ Γ i) (y : Tmᵛ Γ (type-of (belowᵛ h))) (r o : Int ⌊ Γ ⌋) (u : On-further h r) (v : On-further h o) (w : Fitᵛ h y r o u v) where
  Reachingᴷ : Kan (Γ ▷Fᵛ faceᵛ h) i
  Reachingᴷ = Fibreᴷ (topᵛ h) (belowᵛ h [ pFᵛ {r = faceᵛ h} ]ᴷᵛ) (mapᵛ h) (y [ pFᵛ {r = faceᵛ h} ]ᵛ refl)

  exact-at : ∀ {Δ} (σ : Subᵛ Δ (Γ ▷Fᵛ faceᵛ h)) (x : Tmᵛ Δ (type-of (topᵛ h) [ σ ]ᵛᵀ)) → callᵛ {T = type-of (topᵛ h) [ σ ]ᵛᵀ} {type-of (belowᵛ h) [ pFᵛ {r = faceᵛ h} ∘ᵛ σ ]ᵛᵀ} (mapᵛ h [ σ ]ᵛ refl) x ≡ω y [ pFᵛ {r = faceᵛ h} ∘ᵛ σ ]ᵛ refl → Tmᵛ Δ (type-of Reachingᴷ [ σ ]ᵛᵀ)
  exact-at σ x e = exactlyᵛ {T = topᵛ h [ σ ]ᴷᵛ} {belowᵛ h [ pFᵛ {r = faceᵛ h} ∘ᵛ σ ]ᴷᵛ} {mapᵛ h [ σ ]ᵛ refl} {y [ pFᵛ {r = faceᵛ h} ∘ᵛ σ ]ᵛ refl} x e refl

  first-knownᵛ : Tmᵛ (Γ ▷Fᵛ faceᵛ h ▷Fᵛ r [ pF ]I) (type-of Reachingᴷ [ pFᵛ {r = r [ pF ]I} ]ᵛᵀ)
  first-knownᵛ = exact-at (pFᵛ {r = r [ pF ]I}) u (Fitᵛ.first-image w)

  second-knownᵛ : Tmᵛ (Γ ▷Fᵛ faceᵛ h ▷Fᵛ o [ pF ]I) (type-of Reachingᴷ [ pFᵛ {r = o [ pF ]I} ]ᵛᵀ)
  second-knownᵛ = exact-at (pFᵛ {r = o [ pF ]I}) v (Fitᵛ.second-image w)

  known-agreeᵛ : Agreeingᵛ (type-of Reachingᴷ) (r [ pF ]I) (o [ pF ]I) first-knownᵛ second-knownᵛ
  known-agreeᵛ = agreeingᵛ λ σ a b → same-exactlyᵛ {T = topᵛ h [ σ ]ᴷᵛ} {belowᵛ h [ pFᵛ {r = faceᵛ h} ∘ᵛ σ ]ᴷᵛ} {mapᵛ h [ σ ]ᵛ refl} {y [ pFᵛ {r = faceᵛ h} ∘ᵛ σ ]ᵛ refl} (agreeᵛ (Fitᵛ.agreed w) σ a b)
    (moved-terms (furtherᵛ h r σ a) (Fitᵛ.first-image w)) (moved-terms (furtherᵛ h o σ b) (Fitᵛ.second-image w))
  -- An element on the whole face that agrees with those known before
  record Liftᵛ : Setω₁ where
    constructor liftᵛ
    field
      liftedᵛ : Tmᵛ (Γ ▷Fᵛ faceᵛ h) (type-of Reachingᴷ)
      lifted-firstᵛ : ∀ {Δ} (σ : Subᵛ Δ (Γ ▷Fᵛ faceᵛ h)) (a : r [ pF ∘ ⌊ σ ⌋ˢ ]I ≡ finish) → liftedᵛ [ σ ]ᵛ refl ≡ω first-knownᵛ [ furtherᵛ h r σ a ]ᵛ refl
      lifted-secondᵛ : ∀ {Δ} (σ : Subᵛ Δ (Γ ▷Fᵛ faceᵛ h)) (b : o [ pF ∘ ⌊ σ ⌋ˢ ]I ≡ finish) → liftedᵛ [ σ ]ᵛ refl ≡ω second-knownᵛ [ furtherᵛ h o σ b ]ᵛ refl

  module _ (l : Liftᵛ) where
    open Liftᵛ l
    module R = Returnᵛ h y r

    way-stillᵛ : R.F.Staysᵛ liftedᵛ
    way-stillᵛ = stays-exactlyᵛ {A = belowᵛ h} {y} {r} {faceᵛ h} {topᵛ h} {mapᵛ h} {liftedᵛ} (λ σ a → u [ furtherᵛ h r σ a ]ᵛ refl) (λ σ a → moved-terms (furtherᵛ h r σ a) (Fitᵛ.first-image w)) lifted-firstᵛ

    resultᵛ : Tmᵛ Γ (Gluedᵛ h)
    resultᵛ = R.backᵛ liftedᵛ way-stillᵛ
    element-at : ∀ {Δ} (σ : Subᵛ Δ (Γ ▷Fᵛ faceᵛ h)) {x : Tmᵛ Δ (type-of (topᵛ h) [ σ ]ᵛᵀ)} {e : _} → liftedᵛ [ σ ]ᵛ refl ≡ω exact-at σ x e → R.F.topᶠ liftedᵛ [ σ ]ᵛ refl ≡ω x
    element-at σ {x} {e} s = congω (λ z → elementᵛ {T = topᵛ h [ σ ]ᴷᵛ} {belowᵛ h [ pFᵛ {r = faceᵛ h} ∘ᵛ σ ]ᴷᵛ} {mapᵛ h [ σ ]ᵛ refl} {y [ pFᵛ {r = faceᵛ h} ∘ᵛ σ ]ᵛ refl} z refl refl) s
    -- Where the face and o are reached, the result is the element known there.
    result-topᵛ : (f : faceᵛ h ≡ finish) (b : o ≡ finish) → at-topᵛ h f resultᵛ ≡ω v [ furtherᵛ h o (_,Fᵛ_ {r = faceᵛ h} idᵛ f) b ]ᵛ refl
    result-topᵛ f b = transω (R.back-topᵛ liftedᵛ way-stillᵛ f) (element-at (_,Fᵛ_ {r = faceᵛ h} idᵛ f) (lifted-secondᵛ (_,Fᵛ_ {r = faceᵛ h} idᵛ f) b))

    -- Where r is reached, it is the element with the same parts.
    result-stillᵛ : (a : r ≡ finish) (t : Tmᵛ Γ (Gluedᵛ h)) → u [ furtherᵛ h r idᵛ (cong (_[ pF ]I) a) ]ᵛ refl ≡ω on-the-faceᵛ h t → y ≡ω unglueᵛ h t refl → resultᵛ ≡ω t
    result-stillᵛ a t e e' = R.back-stillᵛ liftedᵛ way-stillᵛ a t (transω (element-at idᵛ (lifted-firstᵛ idᵛ (cong (_[ pF ]I) a))) e) e'
    module P = Moved ⌊ h ⌋ᴳ ⌊ y ⌋ᵗ r o ⌊ u ⌋ᵗ ⌊ v ⌋ᵗ

    syn-result : (w' : Fit ⌊ h ⌋ᴳ ⌊ y ⌋ᵗ r o ⌊ u ⌋ᵗ ⌊ v ⌋ᵗ) (l' : P.Lift w') → ⌊ liftedᵛ ⌋ᵗ ≡ P.Lift.lifted l' → ⌊ resultᵛ ⌋ᵗ ≡ P.result w' l'
    syn-result w' l' e = from e (P.way-still w' l')
      where
      from : ∀ {z} → ⌊ liftedᵛ ⌋ᵗ ≡ z → (s : _) → ⌊ resultᵛ ⌋ᵗ ≡ Terms.GluedBack.back ⌊ h ⌋ᴳ ⌊ y ⌋ᵗ r z s
      from refl s = R.syn-back liftedᵛ way-stillᵛ s
module _ {Γ Δ : Conᵛ} {i : Nat} (h : Gluingᵛ Γ i) (y : Tmᵛ Γ (type-of (belowᵛ h))) (r o : Int ⌊ Γ ⌋) (u : On-further h r) (v : On-further h o) (w : Fitᵛ h y r o u v) (σ : Subᵛ Δ Γ) where
  private
    module B = Movedᵛ h y r o u v w
    module D = Movedᵛ (h [ σ ]ᴳᵛ) (y [ σ ]ᵛ refl) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) (moved-further h r u σ) (moved-further h o v σ) (moved-fit w σ)

  result-moved : (l : B.Liftᵛ) (l' : D.Liftᵛ) → B.Liftᵛ.liftedᵛ l [ _↑Fᵛ {r = faceᵛ h} σ ]ᵛ refl ≡ω D.Liftᵛ.liftedᵛ l' → B.resultᵛ l [ σ ]ᵛ refl ≡ω D.resultᵛ l'
  result-moved l l' e = from e (D.way-stillᵛ l')
    where
    from : ∀ {z} → B.Liftᵛ.liftedᵛ l [ _↑Fᵛ {r = faceᵛ h} σ ]ᵛ refl ≡ω z → (s : Returnᵛ.F.Staysᵛ (h [ σ ]ᴳᵛ) (y [ σ ]ᵛ refl) (r [ ⌊ σ ⌋ˢ ]I) z) → B.resultᵛ l [ σ ]ᵛ refl ≡ω Returnᵛ.backᵛ (h [ σ ]ᴳᵛ) (y [ σ ]ᵛ refl) (r [ ⌊ σ ⌋ˢ ]I) z s
    from refl s = back-moved h y r (B.Liftᵛ.liftedᵛ l) (B.way-stillᵛ l) σ s
