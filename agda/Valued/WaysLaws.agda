import Cubes.Decisions

module Valued.WaysLaws (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
import Terms.Ways
open Terms.Ways using (Meeting)
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Ways Variables decisions

-- The laws of a composition, for lines that are only known to be equal to the ones expected
syn-compose-from : (A : Kan Γᵛ i) (r o : Int ⌊ Γᵛ ⌋) (x : Tmᵛ (Γᵛ ▷Fᵛ r ▷Iᵛ) (type-of A [ pFᵛ {r = r} ∘ᵛ pIᵛ ]ᵛᵀ)) (y : Tmᵛ (Γᵛ ▷Fᵛ o ▷Iᵛ) (type-of A [ pFᵛ {r = o} ∘ᵛ pIᵛ ]ᵛᵀ)) (a : Tmᵛ Γᵛ (type-of A)) (w : Meetingᵛ A r o x y a) →
  ∀ {x' y'} → ⌊ x ⌋ᵗ ≡ x' → ⌊ y ⌋ᵗ ≡ y' → (m : Meeting ⌊ type-of A ⌋ᵀ r o x' y' ⌊ a ⌋ᵗ) → ⌊ composeᵛ A r o x y a w ⌋ᵗ ≡ Terms.Ways.compose ⌊ type-of A ⌋ᵀ r o x' y' ⌊ a ⌋ᵗ m
syn-compose-from A r o x y a w refl refl m = syn-compose A r o x y a w m

compose-moved-to : (A : Kan Γᵛ i) (r o : Int ⌊ Γᵛ ⌋) (x : Tmᵛ (Γᵛ ▷Fᵛ r ▷Iᵛ) (type-of A [ pFᵛ {r = r} ∘ᵛ pIᵛ ]ᵛᵀ)) (y : Tmᵛ (Γᵛ ▷Fᵛ o ▷Iᵛ) (type-of A [ pFᵛ {r = o} ∘ᵛ pIᵛ ]ᵛᵀ)) (a : Tmᵛ Γᵛ (type-of A)) (w : Meetingᵛ A r o x y a) (σ : Subᵛ Δᵛ Γᵛ) →
  ∀ {x' y'} → x [ _↑Fᵛ {r = r} σ ↑Iᵛ ]ᵛ refl ≡ω x' → y [ _↑Fᵛ {r = o} σ ↑Iᵛ ]ᵛ refl ≡ω y' → (w' : Meetingᵛ (A [ σ ]ᴷᵛ) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) x' y' (a [ σ ]ᵛ refl)) →
  composeᵛ A r o x y a w [ σ ]ᵛ refl ≡ω composeᵛ (A [ σ ]ᴷᵛ) (r [ ⌊ σ ⌋ˢ ]I) (o [ ⌊ σ ⌋ˢ ]I) x' y' (a [ σ ]ᵛ refl) w'
compose-moved-to A r o x y a w σ refl refl w' = compose-moved A r o x y a w σ w'
