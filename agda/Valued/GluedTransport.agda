import Cubes.Decisions

module Valued.GluedTransport (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Agda.Primitive using (Propω)
open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Terms.Agreeing
open import Terms.Gluing
open import Syntax.Glued
open import Syntax.Kan using (Unchanging)
open import Terms.GluedLine using (module Glued-line)
open import Terms.GluedMove using (Fit; fit)
open import Terms.GluedOrigins using (module Origins)
open import Terms.GlueMove using (module Given; Equivalent)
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
open import Valued.GluedResults Variables decisions

-- What an element is carried to along a line of types glued along an equivalence, and along a line of compositions of types
module _ {Γ : Conᵛ} {i : Nat} (g : Gluingᵛ (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) (c : Unchangingᴳᵛ g r) (t : Tmᵛ Γ (Gluedᵛ (g [ ⟨ start ⟩Iᵛ ]ᴳᵛ))) where
  private
    module O = Originsᵛ g r c t
    module P (c' : Unchanging (Glued ⌊ g ⌋ᴳ) r) = Origins ⌊ g ⌋ᴳ r c' ⌊ t ⌋ᵗ
    module Q (c' : Unchanging (Glued ⌊ g ⌋ᴳ) r) = Glued-line ⌊ g ⌋ᴳ r c' ⌊ t ⌋ᵗ
  open O.L using (g₁; o; middleᵛ)

  opaque
    given-carried : Equivalentᵛ g₁ → Tmᵛ Γ (Gluedᵛ g₁)
    given-carried e = given-resultᵛ g₁ e middleᵛ r o O.stayed-onᵛ O.moved-onᵛ O.origins-fitᵛ

    composed-carried : Extendingᵛ g₁ → Tmᵛ Γ (Gluedᵛ g₁)
    composed-carried e = composed-resultᵛ g₁ e middleᵛ r o O.stayed-onᵛ O.moved-onᵛ O.origins-fitᵛ
    syn-given-carried : (e : Equivalentᵛ g₁) (e' : Equivalent ⌊ g₁ ⌋ᴳ) → ⌊ e ⌋ᵗ ≡ e' → (c' : Unchanging (Glued ⌊ g ⌋ᴳ) r) → ⌊ given-carried e ⌋ᵗ ≡ Given.given-result ⌊ g₁ ⌋ᴳ e' (Q.middle c') r o (P.stayed-on c') (P.moved-on c') (P.origins-fit c')
    syn-given-carried e _ refl c' = syn-given-from g₁ e r o O.origins-fitᵛ (syn-middle g r c t c') (syn-stayed g r c t c') (syn-moved g r c t c') (P.origins-fit c')
    syn-composed-carried : (e : Extendingᵛ g₁) (e' : Extending ⌊ g₁ ⌋ᴳ) → Plain-extending g₁ e e' → (c' : Unchanging (Glued ⌊ g ⌋ᴳ) r) →
      ⌊ composed-carried e ⌋ᵗ ≡ Extended.composed-result ⌊ g₁ ⌋ᴳ e' (Q.middle c') r o (P.stayed-on c') (P.moved-on c') (P.origins-fit c')
    syn-composed-carried e e' q c' = syn-composed-from g₁ e e' q r o O.origins-fitᵛ (syn-middle g r c t c') (syn-stayed g r c t c') (syn-moved g r c t c') (P.origins-fit c')
