import Cubes.Decisions

module Valued.GivenSource (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Faces
open import Terms.Equivalences
open import Terms.Gluing using (given)
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Equivalences Variables decisions
open import Valued.Gluings Variables decisions

-- An equivalence whose type is given in another way is the same without its values.
given-syn : (r : Int ⌊ Γᵛ ⌋) (T : Kan (Γᵛ ▷Fᵛ r) i) (B : Kan Γᵛ i) {X : Tyᵛ (Γᵛ ▷Fᵛ r) i} (t : Tmᵛ (Γᵛ ▷Fᵛ r) X) (e : type-of (Equivalenceᴷ T (B [ pFᵛ {r = r} ]ᴷᵛ)) ≡ω X)
  (u : Tm (⌊ Γᵛ ⌋ ▷F r) (Equivalence ⌊ type-of T ⌋ᵀ (⌊ type-of B ⌋ᵀ [ pF ]T))) (q : ⌊ X ⌋ᵀ ≡ Equivalence ⌊ type-of T ⌋ᵀ (⌊ type-of B ⌋ᵀ [ pF ]T)) → ⌊ t ⌋ᵗ ≡ u [ id ] q →
  ⌊ givenᵛ r T B (t [ idᵛ ]ᵛ e) ⌋ˣ ≡ given r ⌊ type-of T ⌋ᵀ ⌊ type-of B ⌋ᵀ u
given-syn r T B t e u q h = cong (given r ⌊ type-of T ⌋ᵀ ⌊ type-of B ⌋ᵀ) (cong (_[ id ] same-types e) h)
