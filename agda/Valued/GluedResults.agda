import Cubes.Decisions

module Valued.GluedResults (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Agda.Primitive using (Propω)
open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Terms.Agreeing
open import Terms.Gluing
open import Syntax.Glued
open import Terms.GluedLine using (module Glued-line)
open import Terms.GluedMove using (Fit; fit)
open import Terms.GluedOrigins using (module Origins)
open import Terms.GlueMove using (module Given)
open import Terms.TypeMove using (Extending; module Extended)
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables using (same-terms; moved-terms)
open import Valued.Gluings Variables decisions
open import Valued.GluedType Variables decisions
open import Valued.GluedLine Variables decisions
open import Valued.GluedLineLaws Variables decisions
open import Valued.GluedMove Variables decisions
open import Valued.GluedOrigins Variables decisions
open import Valued.GluedOriginsLaws Variables decisions
open import Valued.GlueMove Variables decisions
open import Valued.TypeMove Variables decisions
open import Valued.TypeMoveLaws Variables decisions

-- What is made for a type glued along an equivalence, and for a composition of types
opaque
  given-resultᵛ : {Γ : Conᵛ} {i : Nat} (h : Gluingᵛ Γ i) (e : Equivalentᵛ h) (y : Tmᵛ Γ (type-of (belowᵛ h))) (r o : Int ⌊ Γ ⌋) (u : On-further h r) (v : On-further h o) (w : Fitᵛ h y r o u v) → Tmᵛ Γ (Gluedᵛ h)
  given-resultᵛ h e y r o u v w = Givenᵛ.resultᵛ h e y r o u v w (Givenᵛ.glue-liftᵛ h e y r o u v w)

  given-resultᵛ-is : {Γ : Conᵛ} {i : Nat} (h : Gluingᵛ Γ i) (e : Equivalentᵛ h) (y : Tmᵛ Γ (type-of (belowᵛ h))) (r o : Int ⌊ Γ ⌋) (u : On-further h r) (v : On-further h o) (w : Fitᵛ h y r o u v) → given-resultᵛ h e y r o u v w ≡ω Givenᵛ.resultᵛ h e y r o u v w (Givenᵛ.glue-liftᵛ h e y r o u v w)
  given-resultᵛ-is h e y r o u v w = refl

opaque
  composed-resultᵛ : {Γ : Conᵛ} {i : Nat} (h : Gluingᵛ Γ i) (e : Extendingᵛ h) (y : Tmᵛ Γ (type-of (belowᵛ h))) (r o : Int ⌊ Γ ⌋) (u : On-further h r) (v : On-further h o) (w : Fitᵛ h y r o u v) → Tmᵛ Γ (Gluedᵛ h)
  composed-resultᵛ h e y r o u v w = Extendedᵛ.resultᵛ h e y r o u v w (Extendedᵛ.extendedᵛ h e y r o u v w)

  composed-resultᵛ-is : {Γ : Conᵛ} {i : Nat} (h : Gluingᵛ Γ i) (e : Extendingᵛ h) (y : Tmᵛ Γ (type-of (belowᵛ h))) (r o : Int ⌊ Γ ⌋) (u : On-further h r) (v : On-further h o) (w : Fitᵛ h y r o u v) → composed-resultᵛ h e y r o u v w ≡ω Extendedᵛ.resultᵛ h e y r o u v w (Extendedᵛ.extendedᵛ h e y r o u v w)
  composed-resultᵛ-is h e y r o u v w = refl

-- The results only depend on the element below and on the elements known on the face.
same-given : (h : Gluingᵛ Γᵛ i) (e : Equivalentᵛ h) (r o : Int ⌊ Γᵛ ⌋) {y y' : Tmᵛ Γᵛ (type-of (belowᵛ h))} {u u' : On-further h r} {v v' : On-further h o} → y ≡ω y' → u ≡ω u' → v ≡ω v' → (w : Fitᵛ h y r o u v) (w' : Fitᵛ h y' r o u' v') →
  given-resultᵛ h e y r o u v w ≡ω given-resultᵛ h e y' r o u' v' w'
same-given h e r o refl refl refl w w' = refl

same-composed : (h : Gluingᵛ Γᵛ i) (e : Extendingᵛ h) (r o : Int ⌊ Γᵛ ⌋) {y y' : Tmᵛ Γᵛ (type-of (belowᵛ h))} {u u' : On-further h r} {v v' : On-further h o} → y ≡ω y' → u ≡ω u' → v ≡ω v' → (w : Fitᵛ h y r o u v) (w' : Fitᵛ h y' r o u' v') →
  composed-resultᵛ h e y r o u v w ≡ω composed-resultᵛ h e y' r o u' v' w'
same-composed h e r o refl refl refl w w' = refl

syn-given-from : (h : Gluingᵛ Γᵛ i) (e : Equivalentᵛ h) (r o : Int ⌊ Γᵛ ⌋) {y : Tmᵛ Γᵛ (type-of (belowᵛ h))} {u : On-further h r} {v : On-further h o} (w : Fitᵛ h y r o u v) {y' : _} {u' : _} {v' : _} → ⌊ y ⌋ᵗ ≡ y' → ⌊ u ⌋ᵗ ≡ u' → ⌊ v ⌋ᵗ ≡ v' → (w' : Fit ⌊ h ⌋ᴳ y' r o u' v') →
  ⌊ given-resultᵛ h e y r o u v w ⌋ᵗ ≡ Given.given-result ⌊ h ⌋ᴳ ⌊ e ⌋ᵗ y' r o u' v' w'
syn-given-from h e r o {y} {u} {v} w refl refl refl w' = trans (same-terms (given-resultᵛ-is h e y r o u v w)) (Givenᵛ.syn-given h e y r o u v w w')

syn-composed-from : (h : Gluingᵛ Γᵛ i) (e : Extendingᵛ h) (e' : Extending ⌊ h ⌋ᴳ) → Plain-extending h e e' → (r o : Int ⌊ Γᵛ ⌋) {y : Tmᵛ Γᵛ (type-of (belowᵛ h))} {u : On-further h r} {v : On-further h o} (w : Fitᵛ h y r o u v) {y' : _} {u' : _} {v' : _} →
  ⌊ y ⌋ᵗ ≡ y' → ⌊ u ⌋ᵗ ≡ u' → ⌊ v ⌋ᵗ ≡ v' → (w' : Fit ⌊ h ⌋ᴳ y' r o u' v') → ⌊ composed-resultᵛ h e y r o u v w ⌋ᵗ ≡ Extended.composed-result ⌊ h ⌋ᴳ e' y' r o u' v' w'
syn-composed-from h e e' q r o {y} {u} {v} w refl refl refl w' = trans (same-terms (composed-resultᵛ-is h e y r o u v w)) (syn-composed h e e' q y r o u v w w')

-- They are moved along a replacement of variables.
module _ {Γ Δ : Conᵛ} {i : Nat} (h : Gluingᵛ Γ i) (y : Tmᵛ Γ (type-of (belowᵛ h))) (r o : Int ⌊ Γ ⌋) (u : On-further h r) (v : On-further h o) (w : Fitᵛ h y r o u v) (σ : Subᵛ Δ Γ) where
  given-result-moved : (e : Equivalentᵛ h) → given-resultᵛ h e y r o u v w [ σ ]ᵛ refl ≡ω
    given-resultᵛ (h [ σ ]ᴳᵛ) (e [ _↑Fᵛ {r = faceᵛ h} σ ]ᵛ refl) (y [ σ ]ᵛ refl) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) (moved-further h r u σ) (moved-further h o v σ) (moved-fit w σ)
  given-result-moved e = transω (moved-terms σ (given-resultᵛ-is h e y r o u v w)) (transω (given-moved h e y r o u v w σ)
    (symω (given-resultᵛ-is (h [ σ ]ᴳᵛ) (e [ _↑Fᵛ {r = faceᵛ h} σ ]ᵛ refl) (y [ σ ]ᵛ refl) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) (moved-further h r u σ) (moved-further h o v σ) (moved-fit w σ))))

  composed-result-moved : (e : Extendingᵛ h) (e' : Extendingᵛ (h [ σ ]ᴳᵛ)) → Moved-extending h e σ e' → composed-resultᵛ h e y r o u v w [ σ ]ᵛ refl ≡ω
    composed-resultᵛ (h [ σ ]ᴳᵛ) e' (y [ σ ]ᵛ refl) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) (moved-further h r u σ) (moved-further h o v σ) (moved-fit w σ)
  composed-result-moved e e' q = transω (moved-terms σ (composed-resultᵛ-is h e y r o u v w)) (transω (composed-moved h e σ e' q y r o u v w)
    (symω (composed-resultᵛ-is (h [ σ ]ᴳᵛ) e' (y [ σ ]ᵛ refl) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) (moved-further h r u σ) (moved-further h o v σ) (moved-fit w σ))))
