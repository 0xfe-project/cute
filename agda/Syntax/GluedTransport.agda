module Syntax.GluedTransport where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Terms.Ways
open import Terms.Equivalences
open import Terms.Nearest
open import Terms.Gluing
open import Syntax.Glued
open import Terms.GluedLine
open import Terms.GluedOrigins
open import Terms.GluedBack
open import Terms.GluedMove
open import Terms.GlueMove
open import Terms.TypeMove

-- What an element is carried to along a line of types that are glued along an equivalence, and along a line of compositions of types
move-given : (s : Int (Γ ▷I)) (T : Ty (Γ ▷I ▷F s) i) (B : Ty (Γ ▷I) i) (e : Tm (Γ ▷I ▷F s) (Equivalence T (B [ pF ]T))) (r : Int Γ) (c : Unchanging (Glued (given-by s T B e)) r) →
  Tm Γ (Glued (given-by s T B e [ ⟨ start ⟩I ]ᴳ)) → Tm Γ (Glued (given-by s T B e [ ⟨ finish ⟩I ]ᴳ))
move-given s T B e r c t = Given.given-result L.g₁ (given-equivalent (s [ ⟨ finish ⟩I ]I) (T [ ⟨ finish ⟩I ↑F ]T) (B [ ⟨ finish ⟩I ]T) (e [ ⟨ finish ⟩I ↑F ] refl)) L.middle r L.o O.stayed-on O.moved-on O.origins-fit
  where
  module L = Glued-line (given-by s T B e) r c t
  module O = Origins (given-by s T B e) r c t

move-composed : (s : Int (Γ ▷I)) {q : Int (Γ ▷I ▷I)} (d : q ≡ s [ pI ]I) (A : Ty (Γ ▷I ▷I ▷F q) i) (B : Ty (Γ ▷I) i) (b : B [ pF {r = s} ]T ≡ A [ sides-start d ]T) (r : Int Γ) (c : Unchanging (Glued (composed-by s {q} d A B b)) r) →
  Tm Γ (Glued (composed-by s {q} d A B b [ ⟨ start ⟩I ]ᴳ)) → Tm Γ (Glued (composed-by s {q} d A B b [ ⟨ finish ⟩I ]ᴳ))
move-composed s {q} d A B b r c t = Extended.composed-result L.g₁
    (composed-extending (s [ ⟨ finish ⟩I ]I) {q [ ⟨ finish ⟩I ↑I ]I} (cong (_[ ⟨ finish ⟩I ↑I ]I) d) (A [ ⟨ finish ⟩I ↑I ↑F ]T) (B [ ⟨ finish ⟩I ]T) (cong (_[ ⟨ finish ⟩I ↑F ]T) b)) L.middle r L.o O.stayed-on O.moved-on O.origins-fit
  where
  module L = Glued-line (composed-by s {q} d A B b) r c t
  module O = Origins (composed-by s {q} d A B b) r c t

postulate
  transp-given : (s : Int (Γ ▷I)) (T : Ty (Γ ▷I ▷F s) i) (B : Ty (Γ ▷I) i) (e : Tm (Γ ▷I ▷F s) (Equivalence T (B [ pF ]T))) (r : Int Γ) (c : Unchanging (Glued (given-by s T B e)) r)
    (t : Tm Γ (Glued (given-by s T B e [ ⟨ start ⟩I ]ᴳ))) → transp (Glued (given-by s T B e)) r c t refl ≡ move-given s T B e r c t
  transp-composed : (s : Int (Γ ▷I)) {q : Int (Γ ▷I ▷I)} (d : q ≡ s [ pI ]I) (A : Ty (Γ ▷I ▷I ▷F q) i) (B : Ty (Γ ▷I) i) (b : B [ pF {r = s} ]T ≡ A [ sides-start d ]T) (r : Int Γ) (c : Unchanging (Glued (composed-by s {q} d A B b)) r)
    (t : Tm Γ (Glued (composed-by s {q} d A B b [ ⟨ start ⟩I ]ᴳ))) → transp (Glued (composed-by s {q} d A B b)) r c t refl ≡ move-composed s {q} d A B b r c t
