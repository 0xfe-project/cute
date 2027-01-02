import Cubes.Decisions

module Valued.TypeMoveLaws (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Agda.Primitive using (Propω)
open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Terms.Agreeing
open import Terms.Equivalences
import Terms.JoinedFaces
open import Terms.Gluing
open import Syntax.Glued
open import Terms.GluedMove using (Fit; module Moved)
open import Terms.TypeMove using (Extending; module Extended; composed-extending)
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables using (same-terms; moved-terms; sides-startᵛ)
open import Valued.Agreeing Variables
open import Valued.JoinedFaces Variables decisions
open import Valued.Equivalences Variables decisions
open import Valued.Carrying Variables decisions
open import Valued.Gluings Variables decisions
open import Valued.GluedType Variables decisions
open import Valued.Nearest Variables decisions
open import Valued.Arrived Variables decisions
open import Valued.GluedMove Variables decisions
open import Valued.TypeMove Variables decisions

-- The terms of an extension with values are those of an extension without.
record Plain-extending {Γ : Conᵛ} {i : Nat} (h : Gluingᵛ Γ i) (e : Extendingᵛ h) (e' : Extending ⌊ h ⌋ᴳ) : Propω where
  constructor plain-extending
  field
    plain-extend : (w : Int ⌊ Γ ▷Fᵛ faceᵛ h ⌋) (y : Tmᵛ (Γ ▷Fᵛ faceᵛ h) (type-of (belowᵛ h) [ pFᵛ {r = faceᵛ h} ]ᵛᵀ)) (x : Tmᵛ (Γ ▷Fᵛ faceᵛ h ▷Fᵛ w) (type-of (topᵛ h) [ pFᵛ {r = w} ]ᵛᵀ))
      (k : image-ofᵛ h (pFᵛ {r = w}) x ≡ω y [ pFᵛ {r = w} ]ᵛ refl) (k' : _) → ⌊ extendᵛ e w y x k ⌋ᵗ ≡ Extending.extend e' w ⌊ y ⌋ᵗ ⌊ x ⌋ᵗ k'
open Plain-extending public

module _ {Γ : Conᵛ} {i : Nat} (h : Gluingᵛ Γ i) (e : Extendingᵛ h) (e' : Extending ⌊ h ⌋ᴳ) (q : Plain-extending h e e') (y : Tmᵛ Γ (type-of (belowᵛ h))) (r o : Int ⌊ Γ ⌋) (u : On-further h r) (v : On-further h o) (w : Fitᵛ h y r o u v)
    (w' : Fit ⌊ h ⌋ᴳ ⌊ y ⌋ᵗ r o ⌊ u ⌋ᵗ ⌊ v ⌋ᵗ) where
  private
    module E = Extendedᵛ h e y r o u v w
    module P = Extended ⌊ h ⌋ᴳ e' ⌊ y ⌋ᵗ r o ⌊ u ⌋ᵗ ⌊ v ⌋ᵗ w'

  syn-known : ⌊ E.K.joinedᵛ ⌋ᵗ ≡ P.known
  syn-known = E.K.syn-joined (Fit.agreed w')

  syn-extended-term : ⌊ E.extended-term ⌋ᵗ ≡ Extending.extend e' P.either (⌊ y ⌋ᵗ [ pF ] refl) P.known P.known-image
  syn-extended-term = from syn-known P.known-image
    where
    from : ∀ {x} → ⌊ E.K.joinedᵛ ⌋ᵗ ≡ x → (k' : _) → ⌊ E.extended-term ⌋ᵗ ≡ Extending.extend e' P.either (⌊ y ⌋ᵗ [ pF ] refl) x k'
    from refl k' = plain-extend q E.either E.y-there E.K.joinedᵛ E.known-imageᵛ k'

  syn-composed : ⌊ E.resultᵛ E.extendedᵛ ⌋ᵗ ≡ P.composed-result
  syn-composed = trans (E.syn-result E.extendedᵛ w' P.extended syn-extended-term) (sym P.composed-result-is)

-- The extension is moved along a replacement of variables.
record Moved-extending {Γ Δ : Conᵛ} {i : Nat} (h : Gluingᵛ Γ i) (e : Extendingᵛ h) (σ : Subᵛ Δ Γ) (e' : Extendingᵛ (h [ σ ]ᴳᵛ)) : Propω where
  constructor moved-extending
  field
    moved-extend : (w : Int ⌊ Γ ▷Fᵛ faceᵛ h ⌋) (y : Tmᵛ (Γ ▷Fᵛ faceᵛ h) (type-of (belowᵛ h) [ pFᵛ {r = faceᵛ h} ]ᵛᵀ)) (x : Tmᵛ (Γ ▷Fᵛ faceᵛ h ▷Fᵛ w) (type-of (topᵛ h) [ pFᵛ {r = w} ]ᵛᵀ))
      (k : image-ofᵛ h (pFᵛ {r = w}) x ≡ω y [ pFᵛ {r = w} ]ᵛ refl)
      (k' : image-ofᵛ (h [ σ ]ᴳᵛ) (pFᵛ {r = w [ ⌊ _↑Fᵛ {r = faceᵛ h} σ ⌋ˢ ]I}) (x [ _↑Fᵛ {r = w} (_↑Fᵛ {r = faceᵛ h} σ) ]ᵛ refl) ≡ω y [ _↑Fᵛ {r = faceᵛ h} σ ∘ᵛ pFᵛ {r = w [ ⌊ _↑Fᵛ {r = faceᵛ h} σ ⌋ˢ ]I} ]ᵛ refl) →
      extendᵛ e w y x k [ _↑Fᵛ {r = faceᵛ h} σ ]ᵛ refl ≡ω extendᵛ e' (w [ ⌊ _↑Fᵛ {r = faceᵛ h} σ ⌋ˢ ]I) (y [ _↑Fᵛ {r = faceᵛ h} σ ]ᵛ refl) (x [ _↑Fᵛ {r = w} (_↑Fᵛ {r = faceᵛ h} σ) ]ᵛ refl) k'
open Moved-extending public

module _ {Γ Δ : Conᵛ} {i : Nat} (h : Gluingᵛ Γ i) (e : Extendingᵛ h) (σ : Subᵛ Δ Γ) (e' : Extendingᵛ (h [ σ ]ᴳᵛ)) (q : Moved-extending h e σ e') (y : Tmᵛ Γ (type-of (belowᵛ h))) (r o : Int ⌊ Γ ⌋) (u : On-further h r) (v : On-further h o) (w : Fitᵛ h y r o u v) where
  private
    module B = Extendedᵛ h e y r o u v w
    module D = Extendedᵛ (h [ σ ]ᴳᵛ) e' (y [ σ ]ᵛ refl) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) (moved-further h r u σ) (moved-further h o v σ) (moved-fit w σ)

  known-moved : B.K.joinedᵛ [ _↑Fᵛ {r = B.either} (_↑Fᵛ {r = faceᵛ h} σ) ]ᵛ refl ≡ω D.K.joinedᵛ
  known-moved = joined-moved (type-of (topᵛ h)) (r [ pF ]I) (o [ pF ]I) u v (Fitᵛ.agreed w) (_↑Fᵛ {r = faceᵛ h} σ) (Fitᵛ.agreed (moved-fit w σ))

  extended-moved : B.extended-term [ _↑Fᵛ {r = faceᵛ h} σ ]ᵛ refl ≡ω D.extended-term
  extended-moved = from known-moved D.known-imageᵛ
    where
    from : ∀ {x} → B.K.joinedᵛ [ _↑Fᵛ {r = B.either} (_↑Fᵛ {r = faceᵛ h} σ) ]ᵛ refl ≡ω x → (k' : image-ofᵛ (h [ σ ]ᴳᵛ) (pFᵛ {r = D.either}) x ≡ω D.y-there [ pFᵛ {r = D.either} ]ᵛ refl) →
      B.extended-term [ _↑Fᵛ {r = faceᵛ h} σ ]ᵛ refl ≡ω extendᵛ e' D.either D.y-there x k'
    from refl k' = moved-extend q B.either B.y-there B.K.joinedᵛ B.known-imageᵛ k'

  composed-moved : B.resultᵛ B.extendedᵛ [ σ ]ᵛ refl ≡ω D.resultᵛ D.extendedᵛ
  composed-moved = result-moved h y r o u v w σ B.extendedᵛ D.extendedᵛ extended-moved

-- A composition of types can extend along its sides.
module _ {Γ : Conᵛ} {i : Nat} (r : Int ⌊ Γ ⌋) {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (A : Kan (Γ ▷Iᵛ ▷Fᵛ s) i) (B : Kan Γ i) (b : B [ pFᵛ {r = r} ]ᴷᵛ ≡ω A [ sides-startᵛ {r = r} {s} c ]ᴷᵛ) where
  composed-extendingᵛ : Extendingᵛ (composed-byᵛ r {s} c A B b)
  composed-extendingᵛ = extendingᵛ (arrivedᵛ (A [ sides-backᵛ {r = r} {s} c ]ᴷᵛ) b) (arrived-onᵛ (A [ sides-backᵛ {r = r} {s} c ]ᴷᵛ) b)

  plain-composed-extending : Plain-extending (composed-byᵛ r {s} c A B b) composed-extendingᵛ (composed-extending r {s} c ⌊ type-of A ⌋ᵀ ⌊ type-of B ⌋ᵀ (plain-kind b))
  plain-composed-extending = plain-extending (syn-arrived (A [ sides-backᵛ {r = r} {s} c ]ᴷᵛ) b)

module _ {Γ Δ : Conᵛ} {i : Nat} (r : Int ⌊ Γ ⌋) {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (A : Kan (Γ ▷Iᵛ ▷Fᵛ s) i) (B : Kan Γ i) (b : B [ pFᵛ {r = r} ]ᴷᵛ ≡ω A [ sides-startᵛ {r = r} {s} c ]ᴷᵛ) (σ : Subᵛ Δ Γ) where
  moved-composed-extending : Moved-extending (composed-byᵛ r {s} c A B b) (composed-extendingᵛ r {s} c A B b) σ
    (composed-extendingᵛ (r [ ⌊ σ ⌋ˢ ]I) {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (A [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᴷᵛ) (B [ σ ]ᴷᵛ) (congω (_[ _↑Fᵛ {r = r} σ ]ᴷᵛ) b))
  moved-composed-extending = moved-extending λ w y x k k' → arrived-moved (A [ sides-backᵛ {r = r} {s} c ]ᴷᵛ) b w y x k (_↑Fᵛ {r = r} σ)
