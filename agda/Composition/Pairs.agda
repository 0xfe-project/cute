module Composition.Pairs where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Pairs
open import Composition
open import Composition.Fill
open import Transport using (Transport)
open import Transport.Functions using (same-pair)
open import Transport.Compositions using (composed-moved; module Along)
import Transport.Pairs

-- The first parts are composed, and the second parts are composed along the line that leads there.
-- The type P stands for the type of pairs, so that it stays short.
module Pairs {Γ : Con} {i : Nat} {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {P : Ty Γ i} (pairs : P ≡ Σ A B) (C : Composition A) (D : Composition B) (T : Transport B) where

  open Transport.Pairs.Parts {A = A} {B} {P} pairs

  module At {Δ} (σ : Sub Δ Γ) {r : Int Δ} {s : Int (Δ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Δ ▷I ▷F s) (P [ σ ∘ pI ∘ pF ]T)) (a : Tm Δ (P [ σ ]T))
      (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl) where

    open Fill {A = A} C σ {r} {s} c (front (σ ∘ pI ∘ pF) u) (front σ a) (cong (front (σ ∘ pF)) b) public

    line : Sub (Δ ▷I) (Γ ▷ A)
    line = (σ ∘ pI) , fill pI qI [ refl ]

    line-at : ∀ {Θ} (δ : Sub Θ Δ) (k : Int Θ) → line ∘ (δ ,I k) ≡ (σ ∘ δ) , fill δ k [ refl ]
    line-at δ k = same-pair refl refl (fill[] pI qI (δ ,I k))

    on-line : ∀ {Θ} (δ : Sub Θ Δ) (k : Int Θ) (f : r [ δ ]I ≡ finish) → line ∘ (δ ,I k) ≡ (σ ∘ δ) , front (σ ∘ δ) (u [ (δ ,I k) ,F reaches δ k f ] refl) [ refl ]
    on-line δ k f = trans (line-at δ k) (same-pair refl refl (fill-on δ k f))

    line-start : line ∘ ⟨ start ⟩I ≡ σ , front σ a [ refl ]
    line-start = trans (line-at id start) (same-pair refl refl (fill-start id))

    line-finish : line ∘ ⟨ finish ⟩I ≡ σ , fill id finish [ refl ]
    line-finish = line-at id finish

    on-sides : r [ pI ∘ pF {r = s} ]I ≡ finish
    on-sides = trans (sym (cong (_[ pF ]I) c)) on-face

    second-sides : Tm (Δ ▷I ▷F s) (B [ line ∘ pF ]T)
    second-sides = back (σ ∘ pI ∘ pF) u [ id ] cong (B [_]T) (on-line (pI ∘ pF) (qI [ pF ]I) on-sides)

    second-base : Tm Δ (B [ line ∘ ⟨ start ⟩I ]T)
    second-base = back σ a [ id ] cong (B [_]T) line-start

    same-back : ∀ {Θ} (δ : Sub Θ Γ) {v w : Tm Θ (P [ δ ]T)} → v ≡ w → (X : Ty Θ i) (e : X ≡ B [ δ , front δ v [ refl ] ]T) (e' : X ≡ B [ δ , front δ w [ refl ] ]T) →
      back δ v [ id ] e ≡ back δ w [ id ] e'
    same-back δ refl X e e' = refl

    second-meet : second-base [ pF {r = r} ] refl ≡ second-sides [ sides-start c ] refl
    second-meet = same-back (σ ∘ pF) b (B [ line ∘ (pF ,I start) ]T) (cong (λ τ → B [ τ ∘ pF ]T) line-start) (cong (λ τ → B [ τ ∘ sides-start c ]T) (on-line (pI ∘ pF) (qI [ pF ]I) on-sides))

    second-part : Tm Δ (B [ line ∘ ⟨ finish ⟩I ]T)
    second-part = Along.composed {A = B} D T line {r} {s} c second-sides second-base second-meet

    composed : Tm Δ (P [ σ ]T)
    composed = both σ (fill id finish) (second-part [ id ] cong (B [_]T) (sym line-finish))

  -- Where the face is reached, both parts are where the sides finish.
  module _ {Δ} {σ : Sub Δ Γ} {r : Int Δ} {s : Int (Δ ▷I)} {c : s ≡ r [ pI ]I} {u : Tm (Δ ▷I ▷F s) (P [ σ ∘ pI ∘ pF ]T)} {a : Tm Δ (P [ σ ]T)}
      {b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl} where
    private module H = At σ {r} {s} c u a b

    reached : (f : r ≡ finish) → H.composed ≡ u [ sides-finish c f ] refl
    reached f = trans (same-both σ (H.fill-on id finish f) same-type
          (cong (λ v → v [ id ] cong (B [_]T) (sym H.line-finish)) (Along.composed-reached {A = B} D T H.line {r} {s} c H.second-sides H.second-base H.second-meet id f (H.reaches id finish f))))
        (whole (cong (_[ σ ]T) pairs) (u [ sides-finish c f ] refl))
      where
      same-type : B [ σ , H.fill id finish [ refl ] ]T ≡ B [ σ , H.of-side id finish f [ refl ] ]T
      same-type = cong (λ v → B [ σ , v [ refl ] ]T) (H.fill-on id finish f)

    module _ {Θ} (δ : Sub Θ Δ) where
      private module H' = At (σ ∘ δ) {r [ δ ]I} {s [ δ ↑I ]I} (cong (_[ δ ↑I ]I) c) (u [ δ ↑I ↑F ] refl) (a [ δ ] refl) (cong (λ v → v [ δ ↑F ] refl) b)

      way-moved : ∀ {Ω} (τ : Sub Ω Θ) (k : Int Ω) → H.fill (δ ∘ τ) k ≡ H'.fill τ k
      way-moved τ k = fill-moved C σ {r} {s} c (front (σ ∘ pI ∘ pF) u) (front σ a) (cong (front (σ ∘ pF)) b) δ τ k

      line-moved : H.line ∘ (δ ↑I) ≡ H'.line
      line-moved = trans (H.line-at (δ ∘ pI) qI) (same-pair refl refl (way-moved pI qI))

      second-moved : (e : B [ H'.line ∘ ⟨ finish ⟩I ]T ≡ B [ H.line ∘ (δ ,I finish) ]T) → H.second-part [ δ ] e ≡ H'.second-part
      second-moved = composed-moved {A = B} D T H.line {r} {s} {c} {H.second-sides} {H.second-base} {H.second-meet} δ {H'.line} {r [ δ ]I} {s [ δ ↑I ]I} {cong (_[ δ ↑I ]I) c}
        {H'.second-sides} {H'.second-base} {H'.second-meet} line-moved refl refl on-face (cong (λ l → B [ l ∘ pF ]T) (sym line-moved)) refl
        (cong (λ l → B [ l ∘ ⟨ start ⟩I ]T) (sym line-moved)) refl

      replaced : H.composed [ δ ] refl ≡ H'.composed
      replaced = same-both (σ ∘ δ) (trans (H.fill[] id finish δ) (way-moved id finish)) same-type
          (cong (λ v → v [ id ] cong (B [_]T) (trans same-end (sym H'.line-finish))) (second-moved (cong (λ l → B [ l ∘ ⟨ finish ⟩I ]T) (sym line-moved))))
        where
        same-end : (σ ∘ δ) , H.fill id finish [ δ ] refl [ refl ] ≡ (σ ∘ δ) , H'.fill id finish [ refl ]
        same-end = same-pair refl refl (trans (H.fill[] id finish δ) (way-moved id finish))
        same-type : B [ (σ ∘ δ) , H.fill id finish [ δ ] refl [ refl ] ]T ≡ B [ (σ ∘ δ) , H'.fill id finish [ refl ] ]T
        same-type = cong (B [_]T) same-end

pairs : {A : Ty Γ i} {B : Ty (Γ ▷ A) i} {P : Ty Γ i} → P ≡ Σ A B → Composition A → Composition B → Transport B → Composition P
pairs {A = A} {B} {P} e C D T = record { compose = λ σ {r} {s} → At.composed σ {r} {s}
    ; compose[] = λ {_} {_} {σ} {r} {s} {c} {u} {a} {b} → replaced {σ = σ} {r} {s} {c} {u} {a} {b}
    ; compose-reached = λ {_} {σ} {r} {s} {c} {u} {a} {b} → reached {σ = σ} {r} {s} {c} {u} {a} {b} }
  where
  open Pairs {A = A} {B} {P} e C D T
