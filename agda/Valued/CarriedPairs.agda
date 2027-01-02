import Cubes.Decisions

module Valued.CarriedPairs (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Pairs
open import Syntax.Kan
import Terms.CarriedPairs
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Pairs Variables
open import Valued.Moves Variables
open import Valued.Families Variables
open import Valued.Covering Variables decisions

-- What a pair is carried to along a line of types of pairs, together with its values
module Carry-pairᵛ {Γ : Conᵛ} {i : Nat} (F : Familyᵛ (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) (c : Unchangingᶠ F r) where

  A : Kan (Γ ▷Iᵛ) i
  A = domᵛ F
  B : Kan (Γ ▷Iᵛ ▷ᵛ type-of A) i
  B = codᵛ F

  forth-line : Kan (Γ ▷Iᵛ ▷Iᵛ) i
  forth-line = A [ (pIᵛ ∘ᵛ pIᵛ) ,Iᵛ (qI [ pI ]I ∩ qI) ]ᴷᵛ

  forth-unchanging : Unchangingᵛ forth-line (r [ pI ]I ∪ opposite qI)
  forth-unchanging = unchanging-bothᵛ {A = forth-line} {r [ pI ]I} {opposite qI}
    (congω (λ F → domᵛ F [ _,Fᵛ_ {r = r} (pIᵛ ∘ᵛ pFᵛ {r = r [ pI ]I} ∘ᵛ pIᵛ) (cong (_[ pI ]I) (on-face {r = r [ pI ]I})) ,Iᵛ (qI [ pF ∘ pI ]I ∩ qI) ]ᴷᵛ) c)
    (congω₀ (λ k → A [ (pIᵛ ∘ᵛ pFᵛ {r = opposite qI} ∘ᵛ pIᵛ) ,Iᵛ (opposite (k [ pI ]I) ∩ qI) ]ᴷᵛ) (on-face {r = opposite qI}))

  module _ (t : Tmᵛ Γ (Σᵛ (type-of A) (type-of B) [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) where
    front : Tmᵛ Γ (type-of A [ ⟨ start ⟩Iᵛ ]ᵛᵀ)
    front = part₁ᵛ {A = type-of A [ ⟨ start ⟩Iᵛ ]ᵛᵀ} {type-of B [ ⟨ start ⟩Iᵛ ↑ᵛ ]ᵛᵀ} t refl refl

    forth : Tmᵛ (Γ ▷Iᵛ) (type-of A)
    forth = transpᵛ forth-line (r [ pI ]I ∪ opposite qI) forth-unchanging (front [ pIᵛ ]ᵛ refl) refl

    forth-stays : ∀ {Δ} (σ : Subᵛ Δ (Γ ▷Iᵛ)) (f : r [ pI ∘ ⌊ σ ⌋ˢ ]I ∪ opposite (qI [ ⌊ σ ⌋ˢ ]I) ≡ finish) (e : type-of A [ σ ]ᵛᵀ ≡ω type-of A [ (pIᵛ ∘ᵛ σ) ,Iᵛ start ]ᵛᵀ) →
      forth [ σ ]ᵛ refl ≡ω front [ pIᵛ ∘ᵛ σ ]ᵛ e
    forth-stays σ f e = transp-reachedᵛ {A = forth-line [ σ ↑Iᵛ ]ᴷᵛ} f

    line : Subᵛ (Γ ▷Iᵛ) (Γ ▷Iᵛ ▷ᵛ type-of A)
    line = ⟨ forth ⟩ᵛ

    result-line : Kan (Γ ▷Iᵛ) i
    result-line = B [ line ]ᴷᵛ

    result-unchanging : Unchangingᵛ result-line r
    result-unchanging = same-resultᵛ c idᵛ (forth [ pFᵛ {r = r} ↑Iᵛ ]ᵛ refl) (forth [ (pFᵛ {r = r} ∘ᵛ pIᵛ) ,Iᵛ start ]ᵛ refl) (at qI)
      (transω (forth-stays (pFᵛ {r = r} ↑Iᵛ) (cong (_∪ opposite qI) (cong (_[ pI ]I) (on-face {r = r}))) (at qI)) (congω (λ (v : Tmᵛ (Γ ▷Fᵛ r ▷Iᵛ) (type-of A [ (pFᵛ {r = r} ∘ᵛ pIᵛ) ,Iᵛ start ]ᵛᵀ)) → v [ idᵛ ]ᵛ at qI)
        (symω (forth-stays ((pFᵛ {r = r} ∘ᵛ pIᵛ) ,Iᵛ start) refl refl))))
      where
      at : (k : Int _) → type-of A [ (pFᵛ {r = r} ∘ᵛ pIᵛ) ,Iᵛ k ]ᵛᵀ ≡ω type-of A [ (pFᵛ {r = r} ∘ᵛ pIᵛ) ,Iᵛ start ]ᵛᵀ
      at k = congω (λ F → type-of (domᵛ F) [ pIᵛ ,Iᵛ k ]ᵛᵀ) c

    line-start : line ∘ᵛ ⟨ start ⟩Iᵛ ≡ω _,_[_]ᵛ {A = type-of A} ⟨ start ⟩Iᵛ front refl
    line-start = congω (λ v → _,_[_]ᵛ {A = type-of A} ⟨ start ⟩Iᵛ v refl) (forth-stays ⟨ start ⟩Iᵛ refl refl)

    back-start : Tmᵛ Γ (type-of B [ line ∘ᵛ ⟨ start ⟩Iᵛ ]ᵛᵀ)
    back-start = part₂ᵛ {A = type-of A [ ⟨ start ⟩Iᵛ ]ᵛᵀ} {type-of B [ ⟨ start ⟩Iᵛ ↑ᵛ ]ᵛᵀ} t refl (congω (type-of B [_]ᵛᵀ) line-start)

    carried-back : Tmᵛ Γ (type-of B [ line ∘ᵛ ⟨ finish ⟩Iᵛ ]ᵛᵀ)
    carried-back = transpᵛ result-line r result-unchanging back-start refl

    carried : Tmᵛ Γ (Σᵛ (type-of A) (type-of B) [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)
    carried = pairᵛ {A = type-of A [ ⟨ finish ⟩Iᵛ ]ᵛᵀ} {type-of B [ ⟨ finish ⟩Iᵛ ↑ᵛ ]ᵛᵀ} (forth [ ⟨ finish ⟩Iᵛ ]ᵛ refl) carried-back refl
