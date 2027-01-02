import Cubes.Decisions

module Valued.CarriedFunctions (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Functions
open import Syntax.Kan
import Terms.CarriedFunctions
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Functions Variables
open import Valued.Moves Variables
open import Valued.Families Variables
open import Valued.Covering Variables decisions

-- What a function is carried to along a line of types of functions, together with its values
module Carry-functionᵛ {Γ : Conᵛ} {i : Nat} (F : Familyᵛ (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) (c : Unchangingᶠ F r) where

  A : Kan (Γ ▷Iᵛ) i
  A = domᵛ F
  B : Kan (Γ ▷Iᵛ ▷ᵛ type-of A) i
  B = codᵛ F

  A₁ : Tyᵛ Γ i
  A₁ = type-of A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ

  there : Subᵛ (Γ ▷ᵛ A₁ ▷Iᵛ) Γ
  there = pᵛ {A = A₁} ∘ᵛ pIᵛ

  back-line : Kan (Γ ▷ᵛ A₁ ▷Iᵛ ▷Iᵛ) i
  back-line = A [ (there ∘ᵛ pIᵛ) ,Iᵛ (qI [ pI ]I ∪ opposite qI) ]ᴷᵛ

  back-unchanging : Unchangingᵛ back-line (r [ p ∘ pI ]I ∪ qI)
  back-unchanging = unchanging-bothᵛ {A = back-line} {r [ p ∘ pI ]I} {qI}
    (transω (at (qI [ pF ∘ pI ]I ∪ opposite qI)) (symω (at finish)))
    (transω (congω₀ (λ k → A [ (there ∘ᵛ pFᵛ {r = qI} ∘ᵛ pIᵛ) ,Iᵛ (k [ pI ]I ∪ opposite qI) ]ᴷᵛ) (on-face {r = qI})) (symω (congω₀ (λ k → A [ (there ∘ᵛ pFᵛ {r = qI} ∘ᵛ pIᵛ) ,Iᵛ (k [ pI ]I ∪ finish) ]ᴷᵛ) (on-face {r = qI}))))
    where
    at : (k : Int _) → A [ (there ∘ᵛ pFᵛ {r = r [ p ∘ pI ]I} ∘ᵛ pIᵛ) ,Iᵛ k ]ᴷᵛ ≡ω A [ (there ∘ᵛ pFᵛ {r = r [ p ∘ pI ]I} ∘ᵛ pIᵛ) ,Iᵛ start ]ᴷᵛ
    at k = congω (λ F → domᵛ F [ _,Fᵛ_ {r = r} (there ∘ᵛ pFᵛ {r = r [ p ∘ pI ]I} ∘ᵛ pIᵛ) (cong (_[ pI ]I) (on-face {r = r [ p {A = ⌊ A₁ ⌋ᵀ} ∘ pI ]I})) ,Iᵛ k ]ᴷᵛ) c

  back : Tmᵛ (Γ ▷ᵛ A₁ ▷Iᵛ) (type-of A [ pᵛ {A = A₁} ↑Iᵛ ]ᵛᵀ)
  back = transpᵛ back-line (r [ p ∘ pI ]I ∪ qI) back-unchanging (qᵛ refl [ pIᵛ ]ᵛ refl) refl

  back-stays : ∀ {Δ} (σ : Subᵛ Δ (Γ ▷ᵛ A₁ ▷Iᵛ)) (f : r [ p ∘ pI ∘ ⌊ σ ⌋ˢ ]I ∪ qI [ ⌊ σ ⌋ˢ ]I ≡ finish) (e : type-of A [ (pᵛ {A = A₁} ↑Iᵛ) ∘ᵛ σ ]ᵛᵀ ≡ω A₁ [ there ∘ᵛ σ ]ᵛᵀ) →
    back [ σ ]ᵛ refl ≡ω qᵛ refl [ pIᵛ ∘ᵛ σ ]ᵛ e
  back-stays σ f e = transp-reachedᵛ {A = back-line [ σ ↑Iᵛ ]ᴷᵛ} f

  line : Subᵛ (Γ ▷ᵛ A₁ ▷Iᵛ) (Γ ▷Iᵛ ▷ᵛ type-of A)
  line = _,_[_]ᵛ {A = type-of A} (pᵛ ↑Iᵛ) back refl

  result-line : Kan (Γ ▷ᵛ A₁ ▷Iᵛ) i
  result-line = B [ line ]ᴷᵛ

  result-unchanging : Unchangingᵛ result-line (r [ p ]I)
  result-unchanging = same-resultᵛ c (on-r ,Iᵛ qI) (back [ pFᵛ {r = r'} ↑Iᵛ ]ᵛ refl) (back [ (pFᵛ {r = r'} ∘ᵛ pIᵛ) ,Iᵛ start ]ᵛ refl) (at qI)
    (transω (back-stays (pFᵛ {r = r'} ↑Iᵛ) (cong (_∪ qI) reached) (stay qI)) (congω (λ (v : Tmᵛ _ (type-of A [ (pᵛ {A = A₁} ∘ᵛ pFᵛ {r = r'} ∘ᵛ pIᵛ) ,Iᵛ start ]ᵛᵀ)) → v [ idᵛ ]ᵛ at qI)
      (symω (back-stays ((pFᵛ {r = r'} ∘ᵛ pIᵛ) ,Iᵛ start) reached (stay start)))))
    where
    r' : Int (⌊ Γ ⌋ ▷ ⌊ A₁ ⌋ᵀ)
    r' = r [ p ]I
    reached : r [ p ∘ pF {r = r'} ∘ pI ]I ≡ finish
    reached = cong (_[ pI ]I) (on-face {r = r'})
    on-r : Subᵛ (Γ ▷ᵛ A₁ ▷Fᵛ r' ▷Iᵛ) (Γ ▷Fᵛ r)
    on-r = _,Fᵛ_ {r = r} (pᵛ {A = A₁} ∘ᵛ pFᵛ {r = r'} ∘ᵛ pIᵛ) reached
    at : (k : Int _) → type-of A [ (pᵛ {A = A₁} ∘ᵛ pFᵛ {r = r'} ∘ᵛ pIᵛ) ,Iᵛ k ]ᵛᵀ ≡ω type-of A [ (pᵛ {A = A₁} ∘ᵛ pFᵛ {r = r'} ∘ᵛ pIᵛ) ,Iᵛ start ]ᵛᵀ
    at k = congω (λ F → type-of (domᵛ F) [ on-r ,Iᵛ k ]ᵛᵀ) c
    stay : (k : Int _) → type-of A [ (pᵛ {A = A₁} ∘ᵛ pFᵛ {r = r'} ∘ᵛ pIᵛ) ,Iᵛ k ]ᵛᵀ ≡ω type-of A [ (pᵛ {A = A₁} ∘ᵛ pFᵛ {r = r'} ∘ᵛ pIᵛ) ,Iᵛ finish ]ᵛᵀ
    stay k = transω (at k) (symω (at finish))

  line-finish : line ∘ᵛ ⟨ finish ⟩Iᵛ ≡ω ⟨ finish ⟩Iᵛ ↑ᵛ
  line-finish = congω (λ v → _,_[_]ᵛ {A = type-of A} (pᵛ ,Iᵛ finish) v refl) (back-stays ⟨ finish ⟩Iᵛ refl refl)

  module _ (t : Tmᵛ Γ (Πᵛ (type-of A) (type-of B) [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) where
    from : Tmᵛ (Γ ▷ᵛ A₁) (type-of B [ line ∘ᵛ ⟨ start ⟩Iᵛ ]ᵛᵀ)
    from = appᵛ {A = type-of A [ pᵛ ,Iᵛ start ]ᵛᵀ} {type-of B [ (pᵛ ,Iᵛ start) ↑ᵛ ]ᵛᵀ} (t [ pᵛ ]ᵛ refl) refl (back [ ⟨ start ⟩Iᵛ ]ᵛ refl) refl

    carried : Tmᵛ Γ (Πᵛ (type-of A) (type-of B) [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)
    carried = lamᵛ {A = A₁} {type-of B [ ⟨ finish ⟩Iᵛ ↑ᵛ ]ᵛᵀ} (transpᵛ result-line (r [ p ]I) result-unchanging from (congω (type-of B [_]ᵛᵀ) (symω line-finish))) refl
