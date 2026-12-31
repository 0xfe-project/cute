module Transport.Compositions where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Composition using (Composition; compose; finishes; moved)
open import Transport

-- Sides and a base in types that change along a line. Each side is carried to the finish from the place where it is,
-- the base is carried there from the start, and then they are composed in the type at the finish.
module Along {Γ : Con} {i : Nat} {A : Ty Γ i} (C : Composition A) (T : Transport A) {Δ : Con} (σ : Sub (Δ ▷I) Γ) where

  rest : ∀ {Θ} (δ : Sub Θ Δ) (k : Int Θ) → Sub (Θ ▷I) Γ
  rest δ k = σ ∘ ((δ ∘ pI) ,I (k [ pI ]I ∪ qI))

  rest-still : ∀ {Θ} (δ : Sub Θ Δ) (k : Int Θ) → Still (rest δ k) k
  rest-still δ k = still-where {σ = σ} δ (k [ pI ]I ∪ qI) {finish} {k} (cong (λ k → k [ pI ]I ∪ qI) on-face)

  arrive : ∀ {Θ} (δ : Sub Θ Δ) (k : Int Θ) → Tm Θ (A [ σ ∘ (δ ,I k) ]T) → Tm Θ (A [ σ ∘ (δ ,I finish) ]T)
  arrive δ k v = transport T (rest δ k) k (rest-still δ k) v

  arrive[] : ∀ {Θ Ω} (δ : Sub Θ Δ) (k : Int Θ) (v : Tm Θ (A [ σ ∘ (δ ,I k) ]T)) (τ : Sub Ω Θ) →
    arrive δ k v [ τ ] refl ≡ arrive (δ ∘ τ) (k [ τ ]I) (v [ τ ] refl)
  arrive[] δ k v τ = transport[] T (rest δ k) k (rest-still δ k) v τ

  arrived : ∀ {Θ} (δ : Sub Θ Δ) (v : Tm Θ (A [ σ ∘ (δ ,I finish) ]T)) → arrive δ finish v ≡ v
  arrived δ v = transport-reached T (rest δ finish) finish (rest-still δ finish) v refl refl refl

  module _ {r : Int Δ} {s : Int (Δ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Δ ▷I ▷F s) (A [ σ ∘ pF ]T)) (a : Tm Δ (A [ σ ∘ ⟨ start ⟩I ]T))
      (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl) where
    sides : Tm (Δ ▷I ▷F s) (A [ σ ∘ ⟨ finish ⟩I ∘ pI ∘ pF ]T)
    sides = arrive (pI ∘ pF) (qI [ pF ]I) u

    base : Tm Δ (A [ σ ∘ ⟨ finish ⟩I ]T)
    base = arrive id start a

    meet : base [ pF {r = r} ] refl ≡ sides [ sides-start c ] refl
    meet = trans (arrive[] id start a pF) (trans (cong (arrive pF start) b) (sym (arrive[] (pI ∘ pF) (qI [ pF ]I) u (sides-start c))))

    composed : Tm Δ (A [ σ ∘ ⟨ finish ⟩I ]T)
    composed = compose C (σ ∘ ⟨ finish ⟩I) {r} {s} c sides base meet

    -- Where the face is reached, the result is where the sides finish.
    composed-reached : ∀ {Θ} (δ : Sub Θ Δ) → r [ δ ]I ≡ finish → (g : s [ δ ,I finish ]I ≡ finish) → composed [ δ ] refl ≡ u [ (δ ,I finish) ,F g ] refl
    composed-reached δ f g = trans (finishes C (σ ∘ ⟨ finish ⟩I) {r} {s} c sides base meet δ f g)
      (trans (arrive[] (pI ∘ pF) (qI [ pF ]I) u ((δ ,I finish) ,F g)) (arrived δ (u [ (δ ,I finish) ,F g ] refl)))

-- A composition along a line, after a replacement, is the composition of what its parts are after the replacement.
-- The sides are given with their face written in another way, so that they can be compared more easily.
composed-moved : {A : Ty Γ i} (C : Composition A) (T : Transport A) (σ : Sub (Δ ▷I) Γ) {r : Int Δ} {s : Int (Δ ▷I)} {c : s ≡ r [ pI ]I} {u : Tm (Δ ▷I ▷F s) (A [ σ ∘ pF ]T)}
  {a : Tm Δ (A [ σ ∘ ⟨ start ⟩I ]T)} {b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl} (δ : Sub Θ Δ)
  {σ' : Sub (Θ ▷I) Γ} {r' : Int Θ} {s' : Int (Θ ▷I)} {c' : s' ≡ r' [ pI ]I} {u' : Tm (Θ ▷I ▷F s') (A [ σ' ∘ pF ]T)} {a' : Tm Θ (A [ σ' ∘ ⟨ start ⟩I ]T)}
  {b' : a' [ pF {r = r'} ] refl ≡ u' [ sides-start c' ] refl} → σ ∘ (δ ↑I) ≡ σ' → r [ δ ]I ≡ r' → s [ δ ↑I ]I ≡ s' →
  (g : s [ (δ ↑I) ∘ pF {r = s'} ]I ≡ finish) (d : A [ σ' ∘ pF ]T ≡ A [ σ ∘ (δ ↑I) ∘ pF ]T) → u [ ((δ ↑I) ∘ pF) ,F g ] d ≡ u' →
  (e : A [ σ' ∘ ⟨ start ⟩I ]T ≡ A [ σ ∘ (δ ,I start) ]T) → a [ δ ] e ≡ a' → (e' : A [ σ' ∘ ⟨ finish ⟩I ]T ≡ A [ σ ∘ (δ ,I finish) ]T) →
  Along.composed C T σ {r} {s} c u a b [ δ ] e' ≡ Along.composed C T σ' {r'} {s'} c' u' a' b'
composed-moved {A = A} C T σ {r} {s} {c} {u} {a} {b} δ refl refl refl g d refl e refl e' =
  moved C {σ ∘ ⟨ finish ⟩I} {r} {s} {c} {H.sides c u a b} {H.base c u a b} {H.meet c u a b} δ {σ ∘ (δ ,I finish)} {r [ δ ]I} {s [ δ ↑I ]I} {cong (_[ δ ↑I ]I) c}
    refl refl refl on-face refl (H.arrive[] (pI ∘ pF) (qI [ pF ]I) u (δ ↑I ↑F)) refl (H.arrive[] id start a δ)
  where
  module H = Along C T σ
