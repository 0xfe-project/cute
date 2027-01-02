import Cubes.Decisions

module Valued.GlueMove (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
import Terms.Extension
open import Terms.Agreeing
open import Valued.Agreeing Variables
open import Terms.GluedMove using (Fit; module Moved)
open import Terms.GlueMove using (module Given)
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Functions Variables
open import Valued.Families Variables
open import Valued.FunctionType Variables decisions
open import Valued.Moves Variables
open import Valued.Joins Variables using (same-terms; moved-terms)
open import Valued.Equivalences Variables decisions
open import Valued.Gluings Variables decisions
open import Valued.GluedMove Variables decisions
open import Valued.Extend Variables decisions

syn-nearest-from : {Γ : Conᵛ} (F : Kan Γ i) (s : Tmᵛ Γ (type-of (Singleᴷ F))) (r o : Int ⌊ Γ ⌋) (u : Tmᵛ (Γ ▷Fᵛ r) (type-of F [ pFᵛ {r = r} ]ᵛᵀ)) (v : Tmᵛ (Γ ▷Fᵛ o) (type-of F [ pFᵛ {r = o} ]ᵛᵀ))
  (w : Agreeingᵛ (type-of F) r o u v) {u' : Tm (⌊ Γ ⌋ ▷F r) (⌊ type-of F ⌋ᵀ [ pF ]T)} {v' : Tm (⌊ Γ ⌋ ▷F o) (⌊ type-of F ⌋ᵀ [ pF ]T)} → ⌊ u ⌋ᵗ ≡ u' → ⌊ v ⌋ᵗ ≡ v' →
  (w' : Agreeing ⌊ type-of F ⌋ᵀ r o u' v') →
  ⌊ Extendᵛ.nearestᵛ F s r o u v w ⌋ᵗ ≡ Terms.Extension.Extend.nearest ⌊ type-of F ⌋ᵀ ⌊ s ⌋ᵗ r o u' v' w'
syn-nearest-from F s r o u v w refl refl w' = Extendᵛ.syn-nearest F s r o u v w w'

-- A proof that the map on the face is an equivalence
Equivalentᵛ : Gluingᵛ Γᵛ i → Setω
Equivalentᵛ {Γᵛ = Γ} h = Tmᵛ (Γ ▷Fᵛ faceᵛ h) (type-of (Provenᴷ (topᵛ h) (belowᵛ h [ pFᵛ {r = faceᵛ h} ]ᴷᵛ) (mapᵛ h)))

given-equivalentᵛ : (r : Int ⌊ Γᵛ ⌋) (T : Kan (Γᵛ ▷Fᵛ r) i) (B : Kan Γᵛ i) (e : Tmᵛ (Γᵛ ▷Fᵛ r) (type-of (Equivalenceᴷ T (B [ pFᵛ {r = r} ]ᴷᵛ)))) → Equivalentᵛ (given-byᵛ r T B e)
given-equivalentᵛ r T B e = proof-ofᵛ T (B [ pFᵛ {r = r} ]ᴷᵛ) e

only-of : (h : Gluingᵛ Γᵛ i) → Equivalentᵛ h → (y : Tmᵛ Γᵛ (type-of (belowᵛ h))) → Tmᵛ (Γᵛ ▷Fᵛ faceᵛ h) (type-of (Singleᴷ (Fibreᴷ (topᵛ h) (belowᵛ h [ pFᵛ {r = faceᵛ h} ]ᴷᵛ) (mapᵛ h) (y [ pFᵛ {r = faceᵛ h} ]ᵛ refl))))
only-of h e y = appᵛ {A = type-of (domᵛ F)} {type-of (codᵛ F)} e (to-type {A = Πᴷ F} {Provenᴷ (topᵛ h) (belowᵛ h [ pFᵛ {r = faceᵛ h} ]ᴷᵛ) (mapᵛ h)} (Provenᴷ-is (topᵛ h) (belowᵛ h [ pFᵛ {r = faceᵛ h} ]ᴷᵛ) (mapᵛ h))) (y [ pFᵛ {r = faceᵛ h} ]ᵛ refl) refl
  where F = proven-family (topᵛ h) (belowᵛ h [ pFᵛ {r = faceᵛ h} ]ᴷᵛ) (mapᵛ h)
-- For a type glued along an equivalence, the element on the face comes from the proof of the equivalence.
module Givenᵛ {Γ : Conᵛ} {i : Nat} (h : Gluingᵛ Γ i) (e : Equivalentᵛ h) (y : Tmᵛ Γ (type-of (belowᵛ h))) (r o : Int ⌊ Γ ⌋) (u : On-further h r) (v : On-further h o) (w : Fitᵛ h y r o u v) where
  open Movedᵛ h y r o u v w public

  module N = Extendᵛ Reachingᴷ (only-of h e y) (r [ pF ]I) (o [ pF ]I) first-knownᵛ second-knownᵛ known-agreeᵛ

  glue-liftᵛ : Liftᵛ
  glue-liftᵛ = liftᵛ N.nearestᵛ N.nearest-firstᵛ N.nearest-secondᵛ
  module _ (w' : Fit ⌊ h ⌋ᴳ ⌊ y ⌋ᵗ r o ⌊ u ⌋ᵗ ⌊ v ⌋ᵗ) where
    private
      module Plain = Moved ⌊ h ⌋ᴳ ⌊ y ⌋ᵗ r o ⌊ u ⌋ᵗ ⌊ v ⌋ᵗ w'
      module Q = Given ⌊ h ⌋ᴳ ⌊ e ⌋ᵗ ⌊ y ⌋ᵗ r o ⌊ u ⌋ᵗ ⌊ v ⌋ᵗ w'

    opaque
      unfolding Moved.first-known

      syn-first : ⌊ first-knownᵛ ⌋ᵗ ≡ Plain.first-known
      syn-first = refl

      syn-second : ⌊ second-knownᵛ ⌋ᵗ ≡ Plain.second-known
      syn-second = refl
    syn-lifted : ⌊ N.nearestᵛ ⌋ᵗ ≡ Terms.Extension.Extend.nearest Plain.Reaching Q.only (r [ pF ]I) (o [ pF ]I) Plain.first-known Plain.second-known Plain.known-agree
    syn-lifted = syn-nearest-from Reachingᴷ (only-of h e y) (r [ pF ]I) (o [ pF ]I) first-knownᵛ second-knownᵛ known-agreeᵛ syn-first syn-second Plain.known-agree
    syn-given : ⌊ resultᵛ glue-liftᵛ ⌋ᵗ ≡ Q.given-result
    syn-given = trans (syn-result glue-liftᵛ w' Q.glue-lift syn-lifted) (sym Q.given-result-is)
module _ {Γ Δ : Conᵛ} {i : Nat} (h : Gluingᵛ Γ i) (e : Equivalentᵛ h) (y : Tmᵛ Γ (type-of (belowᵛ h))) (r o : Int ⌊ Γ ⌋) (u : On-further h r) (v : On-further h o) (w : Fitᵛ h y r o u v) (σ : Subᵛ Δ Γ) where
  private
    module B = Givenᵛ h e y r o u v w
    module D = Givenᵛ (h [ σ ]ᴳᵛ) (e [ _↑Fᵛ {r = faceᵛ h} σ ]ᵛ refl) (y [ σ ]ᵛ refl) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) (moved-further h r u σ) (moved-further h o v σ) (moved-fit w σ)

  first-moved : B.first-knownᵛ [ _↑Fᵛ {r = r [ pF ]I} (_↑Fᵛ {r = faceᵛ h} σ) ]ᵛ refl ≡ω D.first-knownᵛ
  first-moved = refl

  second-moved : B.second-knownᵛ [ _↑Fᵛ {r = o [ pF ]I} (_↑Fᵛ {r = faceᵛ h} σ) ]ᵛ refl ≡ω D.second-knownᵛ
  second-moved = refl

  agree-moved : _
  agree-moved = moved-agreeing B.known-agreeᵛ (_↑Fᵛ {r = faceᵛ h} σ)

  near-moved : _
  near-moved = nearest-moved B.Reachingᴷ (only-of h e y) (r [ pF ]I) (o [ pF ]I) B.first-knownᵛ B.second-knownᵛ B.known-agreeᵛ (_↑Fᵛ {r = faceᵛ h} σ) agree-moved

  same-after : _
  same-after = same-nearest D.Reachingᴷ {only-of h e y [ _↑Fᵛ {r = faceᵛ h} σ ]ᵛ refl} {only-of (h [ σ ]ᴳᵛ) (e [ _↑Fᵛ {r = faceᵛ h} σ ]ᵛ refl) (y [ σ ]ᵛ refl)} (r [ ⌊ σ ⌋ˢ ∘ pF ]I) (o [ ⌊ σ ⌋ˢ ∘ pF ]I) refl first-moved second-moved agree-moved D.known-agreeᵛ

  given-moved : B.resultᵛ B.glue-liftᵛ [ σ ]ᵛ refl ≡ω D.resultᵛ D.glue-liftᵛ
  given-moved = result-moved h y r o u v w σ B.glue-liftᵛ D.glue-liftᵛ (transω near-moved same-after)
