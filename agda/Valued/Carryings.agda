open import Cubes.Decisions

module Valued.Carryings (decisions : Decisions) where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Terms.Gluing using (Gluing; given-by; composed-by)
open import Syntax.Glued
open import Syntax.GluedTransport
open import Terms.GluedLine using (module Glued-line)
open import Terms.GluedOrigins using (module Origins)
open import Terms.TypeMove using (Extending; composed-extending)
open import Valued.Contexts
open import Valued.Faces
open import Valued.Moves
open import Valued.Carrying decisions using (plain-kind)
open import Valued.Joins using (sides-startᵛ; same-terms; moved-terms)
open import Valued.Cubes
open import Valued.Operations using (moving-by)
open import Valued.Equivalences decisions
open import Valued.Gluings decisions
open import Valued.GluedType decisions
open import Valued.GluedSides decisions using (at-topᵛ)
open import Valued.GluedLine decisions
open import Valued.GlueMove decisions
open import Valued.TypeMove decisions
open import Valued.TypeMoveLaws decisions
open import Valued.GluedOrigins decisions
open import Valued.GluedResults decisions
open import Valued.GluedCarried decisions
open import Valued.GluedTransport decisions
open import Valued.GluedTransportMoves decisions
open import Valued.GluedOperations decisions
open import Valued.CarryingKinds decisions

-- Types glued along an equivalence
module _ {Γ : Conᵛ} {i : Nat} (r : Int ⌊ Γ ⌋) (T : Kan (Γ ▷Fᵛ r) i) (B : Kan Γ i) (e : Tmᵛ (Γ ▷Fᵛ r) (type-of (Equivalenceᴷ T (B [ pFᵛ {r = r} ]ᴷᵛ)))) where
  given-there : ∀ {Δ} (τ : Subᵛ Δ Γ) → Equivalentᵛ (given-byᵛ r T B e [ τ ]ᴳᵛ)
  given-there τ = given-equivalentᵛ (r [ ⌊ τ ⌋ˢ ]I) (T [ _↑Fᵛ {r = r} τ ]ᴷᵛ) (B [ τ ]ᴷᵛ) (e [ _↑Fᵛ {r = r} τ ]ᵛ refl)
  given-there-moved : ∀ {Δ Θ} (τ : Subᵛ Δ Γ) (σ : Subᵛ Θ Δ) → given-there τ [ _↑Fᵛ {r = r [ ⌊ τ ⌋ˢ ]I} σ ]ᵛ refl ≡ω given-there (τ ∘ᵛ σ)
  given-there-moved τ σ = refl
-- The rule for one line of types glued along an equivalence
given-rule : {Γ : Conᵛ} (r : Int (⌊ Γ ⌋ ▷I)) (T : Kan (Γ ▷Iᵛ ▷Fᵛ r) i) (B : Kan (Γ ▷Iᵛ) i) (e : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ r) (type-of (Equivalenceᴷ T (B [ pFᵛ {r = r} ]ᴷᵛ)))) (s : Int ⌊ Γ ⌋) (c : Unchangingᴳᵛ (given-byᵛ r T B e) s)
  (t : Tmᵛ Γ (Gluedᵛ (given-byᵛ r T B e [ ⟨ start ⟩Iᵛ ]ᴳᵛ))) (c' : Unchanging (Glued ⌊ given-byᵛ r T B e ⌋ᴳ) s) →
  ⌊ given-carried (given-byᵛ r T B e) s c t (given-there r T B e ⟨ finish ⟩Iᵛ) ⌋ᵗ ≡ transp (Glued ⌊ given-byᵛ r T B e ⌋ᴳ) s c' ⌊ t ⌋ᵗ refl
given-rule r T B e s c t c' = trans (syn-given-carried (given-byᵛ r T B e) s c t (given-there r T B e ⟨ finish ⟩Iᵛ) _ refl c') (sym (transp-given r ⌊ type-of T ⌋ᵀ ⌊ type-of B ⌋ᵀ ⌊ e ⌋ᵗ s c' ⌊ t ⌋ᵗ))
given-carrying : (r : Int ⌊ Γᵛ ⌋) (T : Kan (Γᵛ ▷Fᵛ r) i) (B : Kan Γᵛ i) (e : Tmᵛ (Γᵛ ▷Fᵛ r) (type-of (Equivalenceᴷ T (B [ pFᵛ {r = r} ]ᴷᵛ)))) → Carryingᵛ (given-byᵛ r T B e)
given-carrying r T B e = equivalence-carrying (given-byᵛ r T B e) (given-there r T B e) (given-there-moved r T B e)
  (λ τ → given-rule (r [ ⌊ τ ⌋ˢ ]I) (T [ _↑Fᵛ {r = r} τ ]ᴷᵛ) (B [ τ ]ᴷᵛ) (e [ _↑Fᵛ {r = r} τ ]ᵛ refl))
-- How a composition of types extends along its sides, without showing how it is made, since Agda takes very long to compare it otherwise
module _ {Γ : Conᵛ} {i : Nat} (r : Int ⌊ Γ ⌋) {q : Int (⌊ Γ ⌋ ▷I)} (d : q ≡ r [ pI ]I) (A : Kan (Γ ▷Iᵛ ▷Fᵛ q) i) (B : Kan Γ i) (b : B [ pFᵛ {r = r} ]ᴷᵛ ≡ω A [ sides-startᵛ {r = r} {q} d ]ᴷᵛ) where
  opaque
    extends : Extendingᵛ (composed-byᵛ r {q} d A B b)
    extends = composed-extendingᵛ r {q} d A B b

opaque
  unfolding extends

  extends-plain : {Γ : Conᵛ} {i : Nat} (r : Int ⌊ Γ ⌋) {q : Int (⌊ Γ ⌋ ▷I)} (d : q ≡ r [ pI ]I) (A : Kan (Γ ▷Iᵛ ▷Fᵛ q) i) (B : Kan Γ i) (b : B [ pFᵛ {r = r} ]ᴷᵛ ≡ω A [ sides-startᵛ {r = r} {q} d ]ᴷᵛ) →
    Plain-extending (composed-byᵛ r {q} d A B b) (extends r {q} d A B b) (composed-extending r {q} d ⌊ type-of A ⌋ᵀ ⌊ type-of B ⌋ᵀ (plain-kind b))
  extends-plain r {q} d A B b = plain-composed-extending r {q} d A B b

  extends-moved : {Γ Δ : Conᵛ} {i : Nat} (r : Int ⌊ Γ ⌋) {q : Int (⌊ Γ ⌋ ▷I)} (d : q ≡ r [ pI ]I) (A : Kan (Γ ▷Iᵛ ▷Fᵛ q) i) (B : Kan Γ i) (b : B [ pFᵛ {r = r} ]ᴷᵛ ≡ω A [ sides-startᵛ {r = r} {q} d ]ᴷᵛ) (σ : Subᵛ Δ Γ) →
    Moved-extending (composed-byᵛ r {q} d A B b) (extends r {q} d A B b) σ
      (extends (r [ ⌊ σ ⌋ˢ ]I) {q [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) d) (A [ _↑Fᵛ {r = q} (σ ↑Iᵛ) ]ᴷᵛ) (B [ σ ]ᴷᵛ) (congω (_[ _↑Fᵛ {r = r} σ ]ᴷᵛ) b))
  extends-moved r {q} d A B b σ = moved-composed-extending r {q} d A B b σ

-- Compositions of types
module _ {Γ : Conᵛ} {i : Nat} (r : Int ⌊ Γ ⌋) {q : Int (⌊ Γ ⌋ ▷I)} (d : q ≡ r [ pI ]I) (A : Kan (Γ ▷Iᵛ ▷Fᵛ q) i) (B : Kan Γ i) (b : B [ pFᵛ {r = r} ]ᴷᵛ ≡ω A [ sides-startᵛ {r = r} {q} d ]ᴷᵛ) where
  composed-there : ∀ {Δ} (τ : Subᵛ Δ Γ) → Extendingᵛ (composed-byᵛ r {q} d A B b [ τ ]ᴳᵛ)
  composed-there τ = extends (r [ ⌊ τ ⌋ˢ ]I) {q [ ⌊ τ ⌋ˢ ↑I ]I} (cong (_[ ⌊ τ ⌋ˢ ↑I ]I) d) (A [ _↑Fᵛ {r = q} (τ ↑Iᵛ) ]ᴷᵛ) (B [ τ ]ᴷᵛ) (congω (_[ _↑Fᵛ {r = r} τ ]ᴷᵛ) b)

  composed-there-moved : ∀ {Δ Θ} (τ : Subᵛ Δ Γ) (σ : Subᵛ Θ Δ) → Moved-extending (composed-byᵛ r {q} d A B b [ τ ]ᴳᵛ) (composed-there τ) σ (composed-there (τ ∘ᵛ σ))
  composed-there-moved τ σ = extends-moved (r [ ⌊ τ ⌋ˢ ]I) {q [ ⌊ τ ⌋ˢ ↑I ]I} (cong (_[ ⌊ τ ⌋ˢ ↑I ]I) d) (A [ _↑Fᵛ {r = q} (τ ↑Iᵛ) ]ᴷᵛ) (B [ τ ]ᴷᵛ) (congω (_[ _↑Fᵛ {r = r} τ ]ᴷᵛ) b) σ
-- The rule for one line of compositions of types
module _ {Γ : Conᵛ} {i : Nat} (r : Int (⌊ Γ ⌋ ▷I)) {q : Int (⌊ Γ ⌋ ▷I ▷I)} (d : q ≡ r [ pI ]I) (A : Kan (Γ ▷Iᵛ ▷Iᵛ ▷Fᵛ q) i) (B : Kan (Γ ▷Iᵛ) i) (b : B [ pFᵛ {r = r} ]ᴷᵛ ≡ω A [ sides-startᵛ {r = r} {q} d ]ᴷᵛ) where
  composed-rule : (s : Int ⌊ Γ ⌋) (c : Unchangingᴳᵛ (composed-byᵛ r {q} d A B b) s)
    (t : Tmᵛ Γ (Gluedᵛ (composed-byᵛ r {q} d A B b [ ⟨ start ⟩Iᵛ ]ᴳᵛ))) (c' : Unchanging (Glued ⌊ composed-byᵛ r {q} d A B b ⌋ᴳ) s) →
    ⌊ composed-carried (composed-byᵛ r {q} d A B b) s c t (composed-there r {q} d A B b ⟨ finish ⟩Iᵛ) ⌋ᵗ ≡ transp (Glued ⌊ composed-byᵛ r {q} d A B b ⌋ᴳ) s c' ⌊ t ⌋ᵗ refl
  composed-rule s c t c' = trans
    (syn-composed-carried (composed-byᵛ r {q} d A B b) s c t (composed-there r {q} d A B b ⟨ finish ⟩Iᵛ) _
      (extends-plain (r [ ⟨ finish ⟩I ]I) {q [ ⟨ finish ⟩I ↑I ]I} (cong (_[ ⟨ finish ⟩I ↑I ]I) d) (A [ _↑Fᵛ {r = q} (⟨ finish ⟩Iᵛ ↑Iᵛ) ]ᴷᵛ) (B [ ⟨ finish ⟩Iᵛ ]ᴷᵛ) (congω (_[ _↑Fᵛ {r = r} ⟨ finish ⟩Iᵛ ]ᴷᵛ) b)) c')
    (sym (transp-composed r {q} d ⌊ type-of A ⌋ᵀ ⌊ type-of B ⌋ᵀ (plain-kind b) s c' ⌊ t ⌋ᵗ))
composed-carrying : (r : Int ⌊ Γᵛ ⌋) {q : Int (⌊ Γᵛ ⌋ ▷I)} (d : q ≡ r [ pI ]I) (A : Kan (Γᵛ ▷Iᵛ ▷Fᵛ q) i) (B : Kan Γᵛ i) (b : B [ pFᵛ {r = r} ]ᴷᵛ ≡ω A [ sides-startᵛ {r = r} {q} d ]ᴷᵛ) → Carryingᵛ (composed-byᵛ r {q} d A B b)
composed-carrying r {q} d A B b = extension-carrying (composed-byᵛ r {q} d A B b) (composed-there r {q} d A B b) (composed-there-moved r {q} d A B b)
  (λ τ → composed-rule (r [ ⌊ τ ⌋ˢ ]I) {q [ ⌊ τ ⌋ˢ ↑I ]I} (cong (_[ ⌊ τ ⌋ˢ ↑I ]I) d) (A [ _↑Fᵛ {r = q} (τ ↑Iᵛ) ]ᴷᵛ) (B [ τ ]ᴷᵛ) (congω (_[ _↑Fᵛ {r = r} τ ]ᴷᵛ) b))
