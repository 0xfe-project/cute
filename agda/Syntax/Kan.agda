module Syntax.Kan where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces

-- The line of types A stays the same where r is reached.
Unchanging : (A : Ty (Γ ▷I) i) → Int Γ → Prop
Unchanging A r = A [ pF {r = r} ↑I ]T ≡ A [ (pF {r = r} ∘ pI) ,I start ]T

unchanging-at : {A : Ty (Γ ▷I) i} {r : Int Γ} → Unchanging A r → (σ : Sub Δ Γ) → Unchanging (A [ σ ↑I ]T) (r [ σ ]I)
unchanging-at c σ = cong (_[ σ ↑F ↑I ]T) c

unchanged : {A : Ty (Γ ▷I) i} {r : Int Γ} → Unchanging A r → r ≡ finish → A [ ⟨ finish ⟩I ]T ≡ A [ ⟨ start ⟩I ]T
unchanged c f = cong (_[ (id ,F f) ,I finish ]T) c

postulate
  transp : (A : Ty (Γ ▷I) i) (r : Int Γ) → Unchanging A r → Tm Γ (A [ ⟨ start ⟩I ]T) → D ≡ A [ ⟨ finish ⟩I ]T → Tm Γ D
  transp[] : {A : Ty (Γ ▷I) i} {r : Int Γ} {c : Unchanging A r} {t : Tm Γ (A [ ⟨ start ⟩I ]T)} {D : Ty Γ i} {d : D ≡ A [ ⟨ finish ⟩I ]T} {σ : Sub Δ Γ} {X : Ty Δ i}
    {e : X ≡ D [ σ ]T} → transp A r c t d [ σ ] e ≡ transp (A [ σ ↑I ]T) (r [ σ ]I) (cong (_[ σ ↑F ↑I ]T) c) (t [ σ ] refl) (trans e (cong (_[ σ ]T) d))
  transp-reached : {A : Ty (Γ ▷I) i} {r : Int Γ} {c : Unchanging A r} {t : Tm Γ (A [ ⟨ start ⟩I ]T)} {D : Ty Γ i} {d : D ≡ A [ ⟨ finish ⟩I ]T} (f : r ≡ finish) →
    transp A r c t d ≡ t [ id ] trans d (unchanged {A = A} c f)
{-# REWRITE transp[] #-}
transp-finish : {A : Ty (Γ ▷I) i} {c : Unchanging A finish} {t : Tm Γ (A [ ⟨ start ⟩I ]T)} {D : Ty Γ i} {d : D ≡ A [ ⟨ finish ⟩I ]T} →
    transp A finish c t d ≡ t [ id ] trans d (unchanged {A = A} c refl)
transp-finish = transp-reached refl
{-# REWRITE transp-finish #-}

postulate
  comp : {A : Ty Γ i} {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)) (a : Tm Γ A) →
    a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl → X ≡ A → Tm Γ X
  comp[] : {A : Ty Γ i} {r : Int Γ} {s : Int (Γ ▷I)} {c : s ≡ r [ pI ]I} {u : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)} {a : Tm Γ A} {b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl}
    {X : Ty Γ i} {Y : Ty Δ i} {e : X ≡ A} {σ : Sub Δ Γ} {e' : Y ≡ X [ σ ]T} →
    comp {A = A} {r} {s} c u a b e [ σ ] e' ≡
      comp {A = A [ σ ]T} {r [ σ ]I} {s [ σ ↑I ]I} (cong (_[ σ ↑I ]I) c) (u [ σ ↑I ↑F ] refl) (a [ σ ] refl) (cong (λ v → v [ σ ↑F ] refl) b) (trans e' (cong (_[ σ ]T) e))
  comp-reached : {A : Ty Γ i} {r : Int Γ} {s : Int (Γ ▷I)} {c : s ≡ r [ pI ]I} {u : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)} {a : Tm Γ A} {b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl}
    {X : Ty Γ i} {e : X ≡ A} (f : r ≡ finish) → comp {A = A} {r} {s} c u a b e ≡ u [ sides-finish c f ] e
{-# REWRITE comp[] #-}
comp-finish : {A : Ty Γ i} {s : Int (Γ ▷I)} {c : s ≡ finish} {u : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)} {a : Tm Γ A} {b : a [ pF {r = finish} ] refl ≡ u [ sides-start c ] refl}
  {X : Ty Γ i} {e : X ≡ A} → comp {A = A} {finish} {s} c u a b e ≡ u [ sides-finish c refl ] e
comp-finish {A = A} = comp-reached {A = A} refl
{-# REWRITE comp-finish #-}

-- A type that depends on another one
record Family (Γ : Con) (i : Nat) : Set where
  constructor family
  field
    dom : Ty Γ i
    cod : Ty (Γ ▷ dom) i
open Family public

_[_]₂ : Family Γ i → Sub Δ Γ → Family Δ i
family A B [ σ ]₂ = family (A [ σ ]T) (B [ σ ↑ ]T)

Unchanging₂ : (F : Family (Γ ▷I) i) → Int Γ → Prop
Unchanging₂ F r = F [ pF {r = r} ↑I ]₂ ≡ F [ (pF {r = r} ∘ pI) ,I start ]₂

same-result : {F G : Family Γ i} → F ≡ G → (σ : Sub Δ Γ) (v : Tm Δ (dom F [ σ ]T)) (w : Tm Δ (dom G [ σ ]T)) (e : dom F [ σ ]T ≡ dom G [ σ ]T) → v ≡ w [ id ] e →
  cod F [ σ , v [ refl ] ]T ≡ cod G [ σ , w [ refl ] ]T
same-result refl σ v w e refl = refl
