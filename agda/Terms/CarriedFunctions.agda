module Terms.CarriedFunctions where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Functions
open import Syntax.Kan
open import Terms.TypesEqual

-- What a function is carried to along a line of types of functions
module Carry-function {Γ : Con} {i : Nat} (F : Family (Γ ▷I) i) (r : Int Γ) (c : Unchanging₂ F r) where

  A = dom F
  B = cod F

  A₁ : Ty Γ _
  A₁ = A [ ⟨ finish ⟩I ]T

  back-line : Ty (Γ ▷ A₁ ▷I ▷I) _
  back-line = A [ (p ∘ pI ∘ pI) ,I (qI [ pI ]I ∪ opposite qI) ]T

  back-unchanging : Unchanging back-line (r [ p ∘ pI ]I ∪ qI)
  back-unchanging = unchanging-both {A = back-line} {r [ p ∘ pI ]I} {qI}
    (trans (cong (λ F → dom F [ ((p ∘ pI ∘ pF ∘ pI) ,F cong (_[ pI ]I) (on-face {r = r [ p {A = A₁} ∘ pI ]I})) ,I (qI [ pF ∘ pI ]I ∪ opposite qI) ]T) c)
      (sym (cong (λ F → dom F [ ((p ∘ pI ∘ pF ∘ pI) ,F cong (_[ pI ]I) (on-face {r = r [ p {A = A₁} ∘ pI ]I})) ,I finish ]T) c)))
    (trans (cong (λ k → A [ (p ∘ pI ∘ pF ∘ pI) ,I (k [ pI ]I ∪ opposite qI) ]T) (on-face {r = qI})) (sym (cong (λ k → A [ (p ∘ pI ∘ pF ∘ pI) ,I (k [ pI ]I ∪ finish) ]T) (on-face {r = qI}))))

  back : Tm (Γ ▷ A₁ ▷I) (A [ p ↑I ]T)
  back = transp back-line (r [ p ∘ pI ]I ∪ qI) back-unchanging (q refl [ pI ] refl) refl

  back-stays : ∀ {Δ} (σ : Sub Δ (Γ ▷ A₁ ▷I)) (f : r [ p ∘ pI ∘ σ ]I ∪ qI [ σ ]I ≡ finish) (e : A [ (p ↑I) ∘ σ ]T ≡ A₁ [ p ∘ pI ∘ σ ]T) → back [ σ ] refl ≡ q refl [ pI ∘ σ ] e
  back-stays σ f e = transp-reached {A = back-line [ σ ↑I ]T} f

  line : Sub (Γ ▷ A₁ ▷I) (Γ ▷I ▷ A)
  line = (p ↑I) , back [ refl ]

  result-line : Ty (Γ ▷ A₁ ▷I) _
  result-line = B [ line ]T

  result-unchanging : Unchanging result-line (r [ p ]I)
  result-unchanging = same-result c (((p ∘ pF ∘ pI) ,F cong (_[ pI ]I) (on-face {r = r [ p {A = A₁} ]I})) ,I qI) (back [ pF ↑I ] refl) (back [ (pF ∘ pI) ,I start ] refl) (cong (λ F → dom F [ ((p ∘ pF ∘ pI) ,F cong (_[ pI ]I) (on-face {r = r [ p {A = A₁} ]I})) ,I qI ]T) c)
    (trans (back-stays (pF ↑I) (cong (_∪ qI) (cong (_[ pI ]I) (on-face {r = r [ p {A = A₁} ]I}))) (stay qI)) (cong (λ (v : Tm (Γ ▷ A₁ ▷F r [ p ]I ▷I) (A [ (p ∘ pF ∘ pI) ,I start ]T)) → v [ id ] cong (λ F → dom F [ ((p ∘ pF ∘ pI) ,F cong (_[ pI ]I) (on-face {r = r [ p {A = A₁} ]I})) ,I qI ]T) c)
      (sym (back-stays ((pF ∘ pI) ,I start) (cong (_[ pI ]I) (on-face {r = r [ p {A = A₁} ]I})) (stay start)))))
    where
    stay : (k : Int _) → A [ (p ∘ pF ∘ pI) ,I k ]T ≡ A [ (p ∘ pF ∘ pI) ,I finish ]T
    stay k = trans (cong (λ F → dom F [ ((p ∘ pF ∘ pI) ,F cong (_[ pI ]I) (on-face {r = r [ p {A = A₁} ]I})) ,I k ]T) c) (sym (cong (λ F → dom F [ ((p ∘ pF ∘ pI) ,F cong (_[ pI ]I) (on-face {r = r [ p {A = A₁} ]I})) ,I finish ]T) c))

  line-finish : line ∘ ⟨ finish ⟩I ≡ ⟨ finish ⟩I ↑
  line-finish = cong (λ v → _,_[_] {A = A} (p ,I finish) v refl) (back-stays ⟨ finish ⟩I refl refl)

  module _ (t : Tm Γ (Π A B [ ⟨ start ⟩I ]T)) where
    from : Tm (Γ ▷ A₁) (B [ line ∘ ⟨ start ⟩I ]T)
    from = app {A = A [ p ,I start ]T} {B [ (p ,I start) ↑ ]T} (t [ p ] refl) refl (back [ ⟨ start ⟩I ] refl) refl

    carried : Tm Γ (Π A B [ ⟨ finish ⟩I ]T)
    carried = lam {A = A₁} {B [ ⟨ finish ⟩I ↑ ]T} (transp result-line (r [ p ]I) result-unchanging from (cong (B [_]T) (sym line-finish))) refl
