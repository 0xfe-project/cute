module Terms.CarriedPairs where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Pairs
open import Syntax.Kan
open import Terms.TypesEqual

-- What a pair is carried to along a line of types of pairs: the first part is carried to every place of the line, and the second part along with it
module Carry-pair {Γ : Con} {i : Nat} (F : Family (Γ ▷I) i) (r : Int Γ) (c : Unchanging₂ F r) (t : Tm Γ (Σ (dom F) (cod F) [ ⟨ start ⟩I ]T)) where

  A = dom F
  B = cod F

  front : Tm Γ (A [ ⟨ start ⟩I ]T)
  front = part₁ {A = A [ ⟨ start ⟩I ]T} {B [ ⟨ start ⟩I ↑ ]T} t refl refl

  forth-line : Ty (Γ ▷I ▷I) _
  forth-line = A [ (pI ∘ pI) ,I (qI [ pI ]I ∩ qI) ]T

  forth-unchanging : Unchanging forth-line (r [ pI ]I ∪ opposite qI)
  forth-unchanging = unchanging-both {A = forth-line} {r [ pI ]I} {opposite qI}
    (cong (λ F → dom F [ ((pI ∘ pF ∘ pI) ,F cong (_[ pI ]I) (on-face {r = r [ pI ]I})) ,I (qI [ pF ∘ pI ]I ∩ qI) ]T) c)
    (cong (λ k → A [ (pI ∘ pF ∘ pI) ,I (opposite (k [ pI ]I) ∩ qI) ]T) (on-face {r = opposite qI}))

  forth : Tm (Γ ▷I) A
  forth = transp forth-line (r [ pI ]I ∪ opposite qI) forth-unchanging (front [ pI ] refl) refl

  forth-stays : ∀ {Δ} (σ : Sub Δ (Γ ▷I)) (f : r [ pI ∘ σ ]I ∪ opposite (qI [ σ ]I) ≡ finish) (e : A [ σ ]T ≡ A [ (pI ∘ σ) ,I start ]T) → forth [ σ ] refl ≡ front [ pI ∘ σ ] e
  forth-stays σ f e = transp-reached {A = forth-line [ σ ↑I ]T} f

  line : Sub (Γ ▷I) (Γ ▷I ▷ A)
  line = ⟨ forth ⟩

  result-line : Ty (Γ ▷I) _
  result-line = B [ line ]T

  result-unchanging : Unchanging result-line r
  result-unchanging = same-result c id (forth [ pF ↑I ] refl) (forth [ (pF ∘ pI) ,I start ] refl) (at qI)
    (trans (forth-stays (pF ↑I) (cong (_∪ opposite qI) (cong (_[ pI ]I) (on-face {r = r}))) (at qI)) (cong (λ (v : Tm (Γ ▷F r ▷I) (A [ (pF ∘ pI) ,I start ]T)) → v [ id ] at qI)
      (sym (forth-stays ((pF ∘ pI) ,I start) refl refl))))
    where
    at : (k : Int _) → A [ (pF ∘ pI) ,I k ]T ≡ A [ (pF ∘ pI) ,I start ]T
    at k = cong (λ F → dom F [ pI ,I k ]T) c

  line-start : line ∘ ⟨ start ⟩I ≡ ⟨ start ⟩I , front [ refl ]
  line-start = cong (λ v → _,_[_] {A = A} ⟨ start ⟩I v refl) (forth-stays ⟨ start ⟩I refl refl)

  carried-back : Tm Γ (B [ line ∘ ⟨ finish ⟩I ]T)
  carried-back = transp result-line r result-unchanging (part₂ {A = A [ ⟨ start ⟩I ]T} {B [ ⟨ start ⟩I ↑ ]T} t refl (cong (B [_]T) line-start)) refl

  carried : Tm Γ (Σ A B [ ⟨ finish ⟩I ]T)
  carried = pair {A = A [ ⟨ finish ⟩I ]T} {B [ ⟨ finish ⟩I ↑ ]T} (forth [ ⟨ finish ⟩I ] refl) carried-back refl
