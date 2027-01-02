import Cubes.Decisions

module Valued.GluedBack (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Agda.Primitive using (Propω)
open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
import Terms.Ways
open Terms.Ways using (Meeting)
open import Terms.GluedBack using (module Follow)
open import Terms.Nearest using (way-back; element)
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables using (same-terms; moved-terms)
open import Valued.Equivalences Variables decisions
open import Valued.Nearest Variables decisions
open import Valued.Ways Variables decisions

-- Following, on a face, the way from an element y to the image of an element there, together with the values
module Followᵛ {Γ : Conᵛ} {i : Nat} (A : Kan Γ i) (y : Tmᵛ Γ (type-of A)) (r o : Int ⌊ Γ ⌋) (T : Kan (Γ ▷Fᵛ o) i) (f : Tmᵛ (Γ ▷Fᵛ o) (Arrowᵛ (type-of T) (type-of A [ pFᵛ {r = o} ]ᵛᵀ)))
    (z : Tmᵛ (Γ ▷Fᵛ o) (type-of (Fibreᴷ T (A [ pFᵛ {r = o} ]ᴷᵛ) f (y [ pFᵛ {r = o} ]ᵛ refl)))) where

  record Staysᵛ : Propω₁ where
    constructor staysᵛ
    field
      at-placeᵛ : ∀ {Δ} (σ : Subᵛ Δ (Γ ▷Fᵛ o)) (k : Int ⌊ Δ ⌋) → r [ pF ∘ ⌊ σ ⌋ˢ ]I ≡ finish →
        way-back-atᵛ {T = T [ σ ]ᴷᵛ} {A [ pFᵛ {r = o} ∘ᵛ σ ]ᴷᵛ} {f [ σ ]ᵛ refl} {y [ pFᵛ {r = o} ∘ᵛ σ ]ᵛ refl} (z [ σ ]ᵛ refl) refl k refl ≡ω y [ pFᵛ {r = o} ∘ᵛ σ ]ᵛ refl

  wayᵛ : Tmᵛ (Γ ▷Fᵛ o ▷Iᵛ) (type-of A [ pFᵛ {r = o} ∘ᵛ pIᵛ ]ᵛᵀ)
  wayᵛ = way-backᵛ {T = T} {A [ pFᵛ {r = o} ]ᴷᵛ} {f} {y [ pFᵛ {r = o} ]ᵛ refl} z

  topᶠ : Tmᵛ (Γ ▷Fᵛ o) (type-of T)
  topᶠ = elementᵛ {T = T} {A [ pFᵛ {r = o} ]ᴷᵛ} {f} {y [ pFᵛ {r = o} ]ᵛ refl} z refl refl

  way-startᵛ : wayᵛ [ ⟨ start ⟩Iᵛ ]ᵛ refl ≡ω y [ pFᵛ {r = o} ]ᵛ refl
  way-startᵛ = way-back-beginsᵛ {T = T} {A [ pFᵛ {r = o} ]ᴷᵛ} {f} {y [ pFᵛ {r = o} ]ᵛ refl} z

  way-finishᵛ : wayᵛ [ ⟨ finish ⟩Iᵛ ]ᵛ refl ≡ω callᵛ {T = type-of T} {type-of A [ pFᵛ {r = o} ]ᵛᵀ} f topᶠ
  way-finishᵛ = way-back-endsᵛ {T = T} {A [ pFᵛ {r = o} ]ᴷᵛ} {f} {y [ pFᵛ {r = o} ]ᵛ refl} z

  syn-way : ⌊ wayᵛ ⌋ᵗ ≡ Follow.way ⌊ type-of A ⌋ᵀ ⌊ y ⌋ᵗ r o ⌊ type-of T ⌋ᵀ ⌊ f ⌋ᵗ ⌊ z ⌋ᵗ
  syn-way = syn-way-back {T = T} {A [ pFᵛ {r = o} ]ᴷᵛ} {f} {y [ pFᵛ {r = o} ]ᵛ refl} z

  module _ (still : Staysᵛ) where
    follow-meetingᵛ : Meetingᵛ A r o (y [ pFᵛ {r = r} ∘ᵛ pIᵛ ]ᵛ refl) wayᵛ y
    follow-meetingᵛ = meetingᵛ refl (symω way-startᵛ) λ σ k a b → symω (transω (way-back-placeᵛ {T = T} {A [ pFᵛ {r = o} ]ᴷᵛ} {f} {y [ pFᵛ {r = o} ]ᵛ refl} z (_,Fᵛ_ {r = o} σ b) k) (Staysᵛ.at-placeᵛ still (_,Fᵛ_ {r = o} σ b) k a))

    opaque
      belowᶠ : Tmᵛ Γ (type-of A)
      belowᶠ = composeᵛ A r o (y [ pFᵛ {r = r} ∘ᵛ pIᵛ ]ᵛ refl) wayᵛ y follow-meetingᵛ

      belowᶠ-is : belowᶠ ≡ω composeᵛ A r o (y [ pFᵛ {r = r} ∘ᵛ pIᵛ ]ᵛ refl) wayᵛ y follow-meetingᵛ
      belowᶠ-is = refl

      -- Where r is reached, the element stays y.
      below-still : ∀ {Δ} (σ : Subᵛ Δ Γ) (a : r [ ⌊ σ ⌋ˢ ]I ≡ finish) → belowᶠ [ σ ]ᵛ refl ≡ω y [ σ ]ᵛ refl
      below-still σ a = compose-first A r o (y [ pFᵛ {r = r} ∘ᵛ pIᵛ ]ᵛ refl) wayᵛ y follow-meetingᵛ σ a

      below-onᵛ : callᵛ {T = type-of T} {type-of A [ pFᵛ {r = o} ]ᵛᵀ} f topᶠ ≡ω belowᶠ [ pFᵛ {r = o} ]ᵛ refl
      below-onᵛ = transω (symω way-finishᵛ) (symω (compose-second A r o (y [ pFᵛ {r = r} ∘ᵛ pIᵛ ]ᵛ refl) wayᵛ y follow-meetingᵛ (pFᵛ {r = o}) on-face))

      syn-below : (still' : Follow.Stays ⌊ type-of A ⌋ᵀ ⌊ y ⌋ᵗ r o ⌊ type-of T ⌋ᵀ ⌊ f ⌋ᵗ ⌊ z ⌋ᵗ) → ⌊ belowᶠ ⌋ᵗ ≡ Follow.below ⌊ type-of A ⌋ᵀ ⌊ y ⌋ᵗ r o ⌊ type-of T ⌋ᵀ ⌊ f ⌋ᵗ ⌊ z ⌋ᵗ still'
      syn-below still' = from syn-way (Follow.follow-meeting ⌊ type-of A ⌋ᵀ ⌊ y ⌋ᵗ r o ⌊ type-of T ⌋ᵀ ⌊ f ⌋ᵗ ⌊ z ⌋ᵗ still')
        where
        from : ∀ {w} → ⌊ wayᵛ ⌋ᵗ ≡ w → (m : Meeting ⌊ type-of A ⌋ᵀ r o (⌊ y ⌋ᵗ [ pF ∘ pI ] refl) w ⌊ y ⌋ᵗ) → ⌊ belowᶠ ⌋ᵗ ≡ Terms.Ways.compose ⌊ type-of A ⌋ᵀ r o (⌊ y ⌋ᵗ [ pF ∘ pI ] refl) w ⌊ y ⌋ᵗ m
        from refl m = syn-compose A r o (y [ pFᵛ {r = r} ∘ᵛ pIᵛ ]ᵛ refl) wayᵛ y follow-meetingᵛ m
