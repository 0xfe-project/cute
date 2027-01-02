import Cubes.Decisions

module Valued.CarryingKinds (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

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
open import Terms.GlueMove using (module Given; given-equivalent)
open import Terms.TypeMove using (Extending; module Extended; composed-extending)
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Carrying Variables using (plain-kind)
open import Valued.Joins Variables using (same-terms; moved-terms)
open import Valued.Cubes Variables
open import Valued.Operations Variables using (moving-by)
open import Valued.Equivalences Variables decisions
open import Valued.Gluings Variables decisions
open import Valued.GluedType Variables decisions
open import Valued.GluedSides Variables decisions using (at-topᵛ)
open import Valued.GluedLine Variables decisions
open import Valued.GlueMove Variables decisions
open import Valued.TypeMove Variables decisions
open import Valued.TypeMoveLaws Variables decisions
open import Valued.GluedOrigins Variables decisions
open import Valued.GluedResults Variables decisions
open import Valued.GluedCarried Variables decisions
open import Valued.GluedTransport Variables decisions
open import Valued.GluedTransportMoves Variables decisions
open import Valued.GluedOperations Variables decisions

-- An element carried along one line of gluings
module _ {Γ : Conᵛ} {i : Nat} (g : Gluingᵛ (Γ ▷Iᵛ) i) (s : Int ⌊ Γ ⌋) (c : Unchangingᴳᵛ g s) (t : Tmᵛ Γ (Gluedᵛ (g [ ⟨ start ⟩Iᵛ ]ᴳᵛ))) where
  private
    module M = Carriedᵛ g s c t
    h : Gluingᵛ Γ i
    h = g [ ⟨ finish ⟩Iᵛ ]ᴳᵛ

  opaque
    unfolding given-carried

    given-stays : (e : Equivalentᵛ h) → (f : s ≡ finish) → given-carried g s c t e ≡ω M.O.L.here idᵛ f finish
    given-stays e f = transω (given-resultᵛ-is h e M.middleᵛ s M.o M.O.stayed-onᵛ M.O.moved-onᵛ M.O.origins-fitᵛ) (M.carried-stillᵛ (Givenᵛ.glue-liftᵛ h e M.middleᵛ s M.o M.O.stayed-onᵛ M.O.moved-onᵛ M.O.origins-fitᵛ) f)

    given-on-top : (e : Equivalentᵛ h) (w : faceᵛ g ≡ finish) (k : Unchangingᵛ (top-ofᵛ g w) s) →
      at-topᵛ h (cong (_[ ⟨ finish ⟩I ]I) w) (given-carried g s c t e) ≡ω transpᵛ (top-ofᵛ g w) s k (at-topᵛ (g [ ⟨ start ⟩Iᵛ ]ᴳᵛ) (cong (_[ ⟨ start ⟩I ]I) w) t) refl
    given-on-top e w k = transω (congω (at-topᵛ h (cong (_[ ⟨ finish ⟩I ]I) w)) (given-resultᵛ-is h e M.middleᵛ s M.o M.O.stayed-onᵛ M.O.moved-onᵛ M.O.origins-fitᵛ)) (M.carried-topᵛ (Givenᵛ.glue-liftᵛ h e M.middleᵛ s M.o M.O.stayed-onᵛ M.O.moved-onᵛ M.O.origins-fitᵛ) w k)

    composed-stays : (e : Extendingᵛ h) → (f : s ≡ finish) → composed-carried g s c t e ≡ω M.O.L.here idᵛ f finish
    composed-stays e f = transω (composed-resultᵛ-is h e M.middleᵛ s M.o M.O.stayed-onᵛ M.O.moved-onᵛ M.O.origins-fitᵛ) (M.carried-stillᵛ (Extendedᵛ.extendedᵛ h e M.middleᵛ s M.o M.O.stayed-onᵛ M.O.moved-onᵛ M.O.origins-fitᵛ) f)

    composed-on-top : (e : Extendingᵛ h) (w : faceᵛ g ≡ finish) (k : Unchangingᵛ (top-ofᵛ g w) s) →
      at-topᵛ h (cong (_[ ⟨ finish ⟩I ]I) w) (composed-carried g s c t e) ≡ω transpᵛ (top-ofᵛ g w) s k (at-topᵛ (g [ ⟨ start ⟩Iᵛ ]ᴳᵛ) (cong (_[ ⟨ start ⟩I ]I) w) t) refl
    composed-on-top e w k = transω (congω (at-topᵛ h (cong (_[ ⟨ finish ⟩I ]I) w)) (composed-resultᵛ-is h e M.middleᵛ s M.o M.O.stayed-onᵛ M.O.moved-onᵛ M.O.origins-fitᵛ)) (M.carried-topᵛ (Extendedᵛ.extendedᵛ h e M.middleᵛ s M.o M.O.stayed-onᵛ M.O.moved-onᵛ M.O.origins-fitᵛ) w k)

  module _ {Δ : Conᵛ} (σ : Subᵛ Δ Γ) (c' : Unchangingᴳᵛ (g [ σ ↑Iᵛ ]ᴳᵛ) (s [ ⌊ σ ⌋ˢ ]I)) where
    given-along : (e : Equivalentᵛ h) (e' : Equivalentᵛ (h [ σ ]ᴳᵛ)) → e [ _↑Fᵛ {r = faceᵛ h} σ ]ᵛ refl ≡ω e' → (t' : Tmᵛ Δ (Gluedᵛ (g [ ⟨ start ⟩Iᵛ ∘ᵛ σ ]ᴳᵛ))) → t [ σ ]ᵛ refl ≡ω t' →
      given-carried g s c t e [ σ ]ᵛ refl ≡ω given-carried (g [ σ ↑Iᵛ ]ᴳᵛ) (s [ ⌊ σ ⌋ˢ ]I) c' t' e'
    given-along e _ refl _ refl = given-carried-moved g s c t σ c' e

    composed-along : (e : Extendingᵛ h) (e' : Extendingᵛ (h [ σ ]ᴳᵛ)) → Moved-extending h e σ e' → (t' : Tmᵛ Δ (Gluedᵛ (g [ ⟨ start ⟩Iᵛ ∘ᵛ σ ]ᴳᵛ))) → t [ σ ]ᵛ refl ≡ω t' →
      composed-carried g s c t e [ σ ]ᵛ refl ≡ω composed-carried (g [ σ ↑Iᵛ ]ᴳᵛ) (s [ ⌊ σ ⌋ˢ ]I) c' t' e'
    composed-along e e' q _ refl = composed-carried-moved g s c t σ c' e e' q
-- How elements of a glued type are carried when the map on the face is an equivalence
module _ {Γ : Conᵛ} {i : Nat} (g : Gluingᵛ Γ i) (E : ∀ {Δ} (τ : Subᵛ Δ Γ) → Equivalentᵛ (g [ τ ]ᴳᵛ))
    (E-moved : ∀ {Δ Θ} (τ : Subᵛ Δ Γ) (σ : Subᵛ Θ Δ) → E τ [ _↑Fᵛ {r = faceᵛ g [ ⌊ τ ⌋ˢ ]I} σ ]ᵛ refl ≡ω E (τ ∘ᵛ σ))
    (rule : ∀ {Δ} (τ : Subᵛ (Δ ▷Iᵛ) Γ) (s : Int ⌊ Δ ⌋) (c : Unchangingᴳᵛ (g [ τ ]ᴳᵛ) s) (t : Tmᵛ Δ (Gluedᵛ (g [ τ ∘ᵛ ⟨ start ⟩Iᵛ ]ᴳᵛ))) (c' : Unchanging (Glued ⌊ g [ τ ]ᴳᵛ ⌋ᴳ) s) →
      ⌊ given-carried (g [ τ ]ᴳᵛ) s c t (E (τ ∘ᵛ ⟨ finish ⟩Iᵛ)) ⌋ᵗ ≡ transp (Glued ⌊ g [ τ ]ᴳᵛ ⌋ᴳ) s c' ⌊ t ⌋ᵗ refl) where
  equivalence-carrying : Carryingᵛ g
  carried equivalence-carrying τ s c t = given-carried (g [ τ ]ᴳᵛ) s c t (E (τ ∘ᵛ ⟨ finish ⟩Iᵛ))
  carried-term equivalence-carrying = rule
  carried-along equivalence-carrying τ s c t σ c' = given-along (g [ τ ]ᴳᵛ) s c t σ c' (E (τ ∘ᵛ ⟨ finish ⟩Iᵛ)) (E (τ ∘ᵛ (⟨ finish ⟩Iᵛ ∘ᵛ σ))) (E-moved (τ ∘ᵛ ⟨ finish ⟩Iᵛ) σ) (t [ σ ]ᵛ refl) refl
  carried-stays equivalence-carrying τ s c t f k = given-stays (g [ τ ]ᴳᵛ) s c t (E (τ ∘ᵛ ⟨ finish ⟩Iᵛ)) f
  carried-on-top equivalence-carrying τ s c t w k = given-on-top (g [ τ ]ᴳᵛ) s c t (E (τ ∘ᵛ ⟨ finish ⟩Iᵛ)) w k
-- How elements of a glued type are carried when an element of the type below can be extended on the face
module _ {Γ : Conᵛ} {i : Nat} (g : Gluingᵛ Γ i) (E : ∀ {Δ} (τ : Subᵛ Δ Γ) → Extendingᵛ (g [ τ ]ᴳᵛ))
    (E-moved : ∀ {Δ Θ} (τ : Subᵛ Δ Γ) (σ : Subᵛ Θ Δ) → Moved-extending (g [ τ ]ᴳᵛ) (E τ) σ (E (τ ∘ᵛ σ)))
    (rule : ∀ {Δ} (τ : Subᵛ (Δ ▷Iᵛ) Γ) (s : Int ⌊ Δ ⌋) (c : Unchangingᴳᵛ (g [ τ ]ᴳᵛ) s) (t : Tmᵛ Δ (Gluedᵛ (g [ τ ∘ᵛ ⟨ start ⟩Iᵛ ]ᴳᵛ))) (c' : Unchanging (Glued ⌊ g [ τ ]ᴳᵛ ⌋ᴳ) s) →
      ⌊ composed-carried (g [ τ ]ᴳᵛ) s c t (E (τ ∘ᵛ ⟨ finish ⟩Iᵛ)) ⌋ᵗ ≡ transp (Glued ⌊ g [ τ ]ᴳᵛ ⌋ᴳ) s c' ⌊ t ⌋ᵗ refl) where
  extension-carrying : Carryingᵛ g
  carried extension-carrying τ s c t = composed-carried (g [ τ ]ᴳᵛ) s c t (E (τ ∘ᵛ ⟨ finish ⟩Iᵛ))
  carried-term extension-carrying = rule
  carried-along extension-carrying τ s c t σ c' = composed-along (g [ τ ]ᴳᵛ) s c t σ c' (E (τ ∘ᵛ ⟨ finish ⟩Iᵛ)) (E (τ ∘ᵛ (⟨ finish ⟩Iᵛ ∘ᵛ σ))) (E-moved (τ ∘ᵛ ⟨ finish ⟩Iᵛ) σ) (t [ σ ]ᵛ refl) refl
  carried-stays extension-carrying τ s c t f k = composed-stays (g [ τ ]ᴳᵛ) s c t (E (τ ∘ᵛ ⟨ finish ⟩Iᵛ)) f
  carried-on-top extension-carrying τ s c t w k = composed-on-top (g [ τ ]ᴳᵛ) s c t (E (τ ∘ᵛ ⟨ finish ⟩Iᵛ)) w k
