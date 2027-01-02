import Cubes.Decisions

module Valued.PartialTerms (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Cubes.Cube Variables using (cube; _⇒_)
open import Cubes.Regions Variables using (regionᶜ)
open import Valued.Contexts Variables
open import Valued.Cubes Variables
open import Valued.Faces Variables
open import Valued.Regions Variables
open import Valued.Operations Variables using (along; along-shift)
open import Valued.Terms Variables
open Decisions decisions

-- A term with a value over every cube that stays in a region
module Given {Γ : Conᵛ} {i : Nat} (A : Tyᵛ Γ i) (t : Tm ⌊ Γ ⌋ ⌊ A ⌋ᵀ) (K : Regionᵛ Γ) (g : ∀ Ψ (σ : Subᵛ (yoᵛ Ψ) Γ) → Everywhere (K [ σ ]ᴿ) → Tmᵛ (yoᵛ Ψ) (A [ σ ]ᵛᵀ))
    (syn-g : ∀ Ψ σ k → ⌊ g Ψ σ k ⌋ᵗ ≡ t [ ⌊ σ ⌋ˢ ] refl) (moved-g : ∀ Ψ σ k Φ (δ : Φ ⇒ Ψ) k' → g Ψ σ k [ onᵛ δ ]ᵛ refl ≡ω g Φ (σ ∘ᵛ onᵛ δ) k') where
  private
    inner : ∀ {Ψ} (τ : Subᵛ (yoᵛ Ψ) (Γ ▷Rᵛ K)) → Everywhere (K [ pRᵛ {K = K} ∘ᵛ τ ]ᴿ)
    inner τ = everywhere-at {K = K [ pRᵛ {K = K} ]ᴿ} (in-region {K = K}) τ

    values : Values (A [ pRᵛ {K = K} ]ᵛᵀ) t
    values Ψ τ = along (A [ pRᵛ {K = K} ∘ᵛ τ ]ᵛᵀ) (g Ψ (pRᵛ {K = K} ∘ᵛ τ) (inner τ)) (syn-g Ψ (pRᵛ {K = K} ∘ᵛ τ) (inner τ))

    values-shift : Values-shift (A [ pRᵛ {K = K} ]ᵛᵀ) t values
    values-shift Ψ τ Φ δ = along-shift (A [ pRᵛ {K = K} ∘ᵛ τ ]ᵛᵀ) (g Ψ (pRᵛ {K = K} ∘ᵛ τ) (inner τ)) (syn-g Ψ _ (inner τ)) δ (moved-g Ψ (pRᵛ {K = K} ∘ᵛ τ) (inner τ) Φ δ (inner (τ ∘ᵛ onᵛ δ))) (syn-g Φ _ (inner (τ ∘ᵛ onᵛ δ)))

  opaque
    given : Tmᵛ (Γ ▷Rᵛ K) (A [ pRᵛ {K = K} ]ᵛᵀ)
    given = valued (A [ pRᵛ {K = K} ]ᵛᵀ) t values values-shift

    syn-given : ⌊ given ⌋ᵗ ≡ t
    syn-given = refl

    given-at : (σ : Subᵛ (yoᵛ Ψ) Γ) (k : Everywhere (K [ σ ]ᴿ)) → given [ _,Rᵛ_ {K = K} σ k ]ᵛ refl ≡ω g Ψ σ k
    given-at {Ψ = Ψ} σ k = transω (symω (tm-at (A [ σ ]ᵛᵀ) (given [ _,Rᵛ_ {K = K} σ k ]ᵛ refl)))
      (transω (same-value-terms (A [ σ ]ᵛᵀ) (t [ ⌊ σ ⌋ˢ ] refl) (at-valued (A [ pRᵛ {K = K} ]ᵛᵀ) t values values-shift (_,Rᵛ_ {K = K} σ k))) (tm-along (A [ σ ]ᵛᵀ) (g Ψ σ k) (syn-g Ψ σ k)))
      where
      same-value-terms : ∀ (B : Tyᵛ (yoᵛ Ψ) i) b {x y : Holdsᵛ B b} → x ≡ y → tmᵛ B b x ≡ω tmᵛ B b y
      same-value-terms B b refl = refl

from-or : ∀ {a b} → (a ≡ true → ⊥ᵖ) → a or b ≡ true → b ≡ true
from-or {true} n e = impossible (n refl)
  where
  impossible : ∀ {P : Prop} → ⊥ᵖ → P
  impossible ()
from-or {false} n e = e

-- Terms on two regions that agree where both are, on both regions together
module Both {Γ : Conᵛ} {i : Nat} (A : Tyᵛ Γ i) (K L : Regionᵛ Γ) (u : Tmᵛ (Γ ▷Rᵛ K) (A [ pRᵛ {K = K} ]ᵛᵀ)) (v : Tmᵛ (Γ ▷Rᵛ L) (A [ pRᵛ {K = L} ]ᵛᵀ)) (e : ⌊ v ⌋ᵗ ≡ ⌊ u ⌋ᵗ)
    (agree : ∀ Ψ (σ : Subᵛ (yoᵛ Ψ) Γ) (a : Everywhere (K [ σ ]ᴿ)) (b : Everywhere (L [ σ ]ᴿ)) → u [ _,Rᵛ_ {K = K} σ a ]ᵛ refl ≡ω v [ _,Rᵛ_ {K = L} σ b ]ᵛ refl) where
  private
    on-second : ∀ {Ψ} (σ : Subᵛ (yoᵛ Ψ) Γ) → Everywhere (K [ σ ]ᴿ ∪ᴿ L [ σ ]ᴿ) → (inside? (K [ σ ]ᴿ) ≡ true → ⊥ᵖ) → Everywhere (L [ σ ]ᴿ)
    on-second σ k n = everywhere {K = L [ σ ]ᴿ} (from-or n (here-inside {K = K [ σ ]ᴿ ∪ᴿ L [ σ ]ᴿ} k))

    pick : ∀ {Ψ} (σ : Subᵛ (yoᵛ Ψ) Γ) → Everywhere (K [ σ ]ᴿ ∪ᴿ L [ σ ]ᴿ) → Whether (inside? (K [ σ ]ᴿ)) → Tmᵛ (yoᵛ Ψ) (A [ σ ]ᵛᵀ)
    pick σ k (it-is f) = u [ _,Rᵛ_ {K = K} σ (everywhere {K = K [ σ ]ᴿ} f) ]ᵛ refl
    pick σ k (it-is-not n) = v [ _,Rᵛ_ {K = L} σ (on-second σ k n) ]ᵛ refl

    pick-first : ∀ {Ψ} (σ : Subᵛ (yoᵛ Ψ) Γ) k (d : Whether (inside? (K [ σ ]ᴿ))) (a : Everywhere (K [ σ ]ᴿ)) → pick σ k d ≡ω u [ _,Rᵛ_ {K = K} σ a ]ᵛ refl
    pick-first σ k (it-is f) a = refl
    pick-first σ k (it-is-not n) a = symω (agree _ σ a (on-second σ k n))

    pick-second : ∀ {Ψ} (σ : Subᵛ (yoᵛ Ψ) Γ) k (d : Whether (inside? (K [ σ ]ᴿ))) (b : Everywhere (L [ σ ]ᴿ)) → pick σ k d ≡ω v [ _,Rᵛ_ {K = L} σ b ]ᵛ refl
    pick-second σ k (it-is f) b = agree _ σ (everywhere {K = K [ σ ]ᴿ} f) b
    pick-second σ k (it-is-not n) b = refl

    pick-syn : ∀ {Ψ} (σ : Subᵛ (yoᵛ Ψ) Γ) k d → ⌊ pick {Ψ} σ k d ⌋ᵗ ≡ ⌊ u ⌋ᵗ [ ⌊ σ ⌋ˢ ] refl
    pick-syn σ k (it-is f) = refl
    pick-syn σ k (it-is-not n) = cong (_[ ⌊ σ ⌋ˢ ] refl) e

    pick-moved : ∀ {Ψ Φ} (σ : Subᵛ (yoᵛ Ψ) Γ) k (d : Whether (inside? (K [ σ ]ᴿ))) (δ : Φ ⇒ Ψ) k' d' → pick σ k d [ onᵛ δ ]ᵛ refl ≡ω pick (σ ∘ᵛ onᵛ δ) k' d'
    pick-moved σ k (it-is f) δ k' d' = symω (pick-first (σ ∘ᵛ onᵛ δ) k' d' (everywhere-at {K = K [ σ ]ᴿ} (everywhere {K = K [ σ ]ᴿ} f) (onᵛ δ)))
    pick-moved σ k (it-is-not n) δ k' d' = symω (pick-second (σ ∘ᵛ onᵛ δ) k' d' (everywhere-at {K = L [ σ ]ᴿ} (on-second σ k n) (onᵛ δ)))

  open Given A ⌊ u ⌋ᵗ (K ∪ᴿ L) (λ Ψ σ k → pick σ k (whether _)) (λ Ψ σ k → pick-syn σ k (whether _)) (λ Ψ σ k Φ δ k' → pick-moved σ k (whether _) δ k' (whether _))
    public renaming (given to both-terms; syn-given to syn-both; given-at to both-at)

  both-first : ∀ {Δ} (σ : Subᵛ Δ Γ) k (a : Everywhere (K [ σ ]ᴿ)) → both-terms [ _,Rᵛ_ {K = K ∪ᴿ L} σ k ]ᵛ refl ≡ω u [ _,Rᵛ_ {K = K} σ a ]ᵛ refl
  both-first σ k a = equal-over-cubes _ _ (cong (_[ ⌊ σ ⌋ˢ ] refl) syn-both) λ Ψ δ →
    transω (both-at (σ ∘ᵛ δ) (everywhere-at {K = K [ σ ]ᴿ ∪ᴿ L [ σ ]ᴿ} k δ)) (pick-first (σ ∘ᵛ δ) _ (whether _) (everywhere-at {K = K [ σ ]ᴿ} a δ))

  both-second : ∀ {Δ} (σ : Subᵛ Δ Γ) k (b : Everywhere (L [ σ ]ᴿ)) → both-terms [ _,Rᵛ_ {K = K ∪ᴿ L} σ k ]ᵛ refl ≡ω v [ _,Rᵛ_ {K = L} σ b ]ᵛ refl
  both-second σ k b = equal-over-cubes _ _ (trans (cong (_[ ⌊ σ ⌋ˢ ] refl) syn-both) (cong (_[ ⌊ σ ⌋ˢ ] refl) (sym e))) λ Ψ δ →
    transω (both-at (σ ∘ᵛ δ) (everywhere-at {K = K [ σ ]ᴿ ∪ᴿ L [ σ ]ᴿ} k δ)) (pick-second (σ ∘ᵛ δ) _ (whether _) (everywhere-at {K = L [ σ ]ᴿ} b δ))

-- The places that reach a face, as a region
is-it : {r : Int Γ} → Reached? r → Bool
is-it (is-reached f) = true
is-it (not-reached n) = false

it-is-reached : {r : Int Γ} (d : Reached? r) → is-it d ≡ true → r ≡ finish
it-is-reached (is-reached f) e = f

reached-is : {r : Int Γ} (d : Reached? r) → r ≡ finish → is-it d ≡ true
reached-is (is-reached f) e = refl
reached-is (not-reached n) e = impossible (n e)
  where
  impossible : ∀ {P : Prop} → ⊥ᵖ → P
  impossible ()

opaque
  unfolding inside? pRᵛ

  faceᴿ : Int ⌊ Γᵛ ⌋ → Regionᵛ Γᵛ
  faceᴿ r = regionᶜ (λ Ψ γ _ → is-it (decide Ψ (r [ γ ]I))) (λ Ψ γ _ e Φ ρ → reached-is (decide Φ (r [ γ ∘ ρ ]I)) (cong (_[ ρ ]I) (it-is-reached (decide Ψ (r [ γ ]I)) e)))

  face-at : {r : Int ⌊ Γᵛ ⌋} {σ : Subᵛ Δᵛ Γᵛ} → faceᴿ {Γᵛ} r [ σ ]ᴿ ≡ω faceᴿ (r [ ⌊ σ ⌋ˢ ]I)
  face-at = refl

  face-everywhere : {r : Int ⌊ Γᵛ ⌋} → r ≡ finish → Everywhere (faceᴿ {Γᵛ} r)
  face-everywhere {r = r} f Ψ γ x = reached-is (decide Ψ (r [ γ ]I)) (cong (_[ γ ]I) f)

  face-reached : {r : Int (cube Ψ)} → Everywhere (faceᴿ {yoᵛ Ψ} r) → r ≡ finish
  face-reached {Ψ = Ψ} {r} e = it-is-reached (decide Ψ r) (here-inside {K = faceᴿ r} e)
{-# REWRITE face-at #-}

-- A term on a face, as a term on its region
module On-face {Γ : Conᵛ} {i : Nat} (A : Tyᵛ Γ i) (o : Int ⌊ Γ ⌋) (t : Tm ⌊ Γ ⌋ ⌊ A ⌋ᵀ) (u : Tmᵛ (Γ ▷Fᵛ o) (A [ pFᵛ {r = o} ]ᵛᵀ)) (e : ⌊ u ⌋ᵗ ≡ t [ pF ] refl) where
  open Given A t (faceᴿ o) (λ Ψ σ k → u [ _,Fᵛ_ {r = o} σ (face-reached k) ]ᵛ refl) (λ Ψ σ k → cong (_[ _,F_ {r = o} ⌊ σ ⌋ˢ (face-reached k) ] refl) e) (λ Ψ σ k Φ δ k' → refl)
    public renaming (given to on-region; syn-given to syn-on-region; given-at to on-region-at)

  on-region-over : ∀ {Δ} (σ : Subᵛ Δ Γ) (f : o [ ⌊ σ ⌋ˢ ]I ≡ finish) → on-region [ _,Rᵛ_ {K = faceᴿ o} σ (face-everywhere f) ]ᵛ refl ≡ω u [ _,Fᵛ_ {r = o} σ f ]ᵛ refl
  on-region-over σ f = equal-over-cubes _ _ (trans (cong (_[ ⌊ σ ⌋ˢ ] refl) syn-on-region) (sym (cong (_[ _,F_ {r = o} ⌊ σ ⌋ˢ f ] refl) e))) λ Ψ δ → on-region-at (σ ∘ᵛ δ) (everywhere-at {K = faceᴿ o [ σ ]ᴿ} (face-everywhere f) δ)

  on-region-there : (f : o ≡ finish) → on-region [ _,Rᵛ_ {K = faceᴿ o} idᵛ (face-everywhere f) ]ᵛ refl ≡ω u [ _,Fᵛ_ {r = o} idᵛ f ]ᵛ refl
  on-region-there f = on-region-over idᵛ f

-- Two terms on a region are equal if they are where the region is reached by a cube.
equal-in-region : (A : Tyᵛ Γᵛ i) (K : Regionᵛ Γᵛ) (x y : Tmᵛ (Γᵛ ▷Rᵛ K) (A [ pRᵛ {K = K} ]ᵛᵀ)) → ⌊ x ⌋ᵗ ≡ ⌊ y ⌋ᵗ →
  (∀ Ψ (σ : Subᵛ (yoᵛ Ψ) Γᵛ) (k : Everywhere (K [ σ ]ᴿ)) → x [ _,Rᵛ_ {K = K} σ k ]ᵛ refl ≡ω y [ _,Rᵛ_ {K = K} σ k ]ᵛ refl) → x ≡ω y
equal-in-region A K x y e h = equal-over-cubes x y e λ Ψ τ → h Ψ (pRᵛ {K = K} ∘ᵛ τ) (everywhere-at {K = K [ pRᵛ {K = K} ]ᴿ} (in-region {K = K}) τ)

module On-face-moved {Γ : Conᵛ} {i : Nat} (A : Tyᵛ Γ i) (o : Int ⌊ Γ ⌋) (t : Tm ⌊ Γ ⌋ ⌊ A ⌋ᵀ) (u : Tmᵛ (Γ ▷Fᵛ o) (A [ pFᵛ {r = o} ]ᵛᵀ)) (e : ⌊ u ⌋ᵗ ≡ t [ pF ] refl)
    {Δ : Conᵛ} (σ : Subᵛ Δ Γ) (u' : Tmᵛ (Δ ▷Fᵛ o [ ⌊ σ ⌋ˢ ]I) (A [ σ ∘ᵛ pFᵛ {r = o [ ⌊ σ ⌋ˢ ]I} ]ᵛᵀ)) (e' : ⌊ u' ⌋ᵗ ≡ t [ ⌊ σ ⌋ˢ ∘ pF ] refl) (h : u [ _↑Fᵛ {r = o} σ ]ᵛ refl ≡ω u') where
  private
    module Here = On-face A o t u e
    module After = On-face (A [ σ ]ᵛᵀ) (o [ ⌊ σ ⌋ˢ ]I) (t [ ⌊ σ ⌋ˢ ] refl) u' e'

  on-region-moved : Here.on-region [ _↑Rᵛ {K = faceᴿ o} σ ]ᵛ refl ≡ω After.on-region
  on-region-moved = equal-in-region (A [ σ ]ᵛᵀ) (faceᴿ (o [ ⌊ σ ⌋ˢ ]I)) _ _ (trans (cong (_[ ⌊ σ ⌋ˢ ] refl) Here.syn-on-region) (sym After.syn-on-region)) λ Ψ δ k →
    transω (Here.on-region-at (σ ∘ᵛ δ) k) (transω (congω (λ w → w [ _,Fᵛ_ {r = o [ ⌊ σ ⌋ˢ ]I} δ (face-reached k) ]ᵛ refl) h) (symω (After.on-region-at δ k)))

module Both-moved {Γ : Conᵛ} {i : Nat} (A : Tyᵛ Γ i) (K L : Regionᵛ Γ) (u : Tmᵛ (Γ ▷Rᵛ K) (A [ pRᵛ {K = K} ]ᵛᵀ)) (v : Tmᵛ (Γ ▷Rᵛ L) (A [ pRᵛ {K = L} ]ᵛᵀ)) (e : ⌊ v ⌋ᵗ ≡ ⌊ u ⌋ᵗ)
    (agree : ∀ Ψ (σ : Subᵛ (yoᵛ Ψ) Γ) (a : Everywhere (K [ σ ]ᴿ)) (b : Everywhere (L [ σ ]ᴿ)) → u [ _,Rᵛ_ {K = K} σ a ]ᵛ refl ≡ω v [ _,Rᵛ_ {K = L} σ b ]ᵛ refl)
    {Δ : Conᵛ} (σ : Subᵛ Δ Γ) (v' : Tmᵛ (Δ ▷Rᵛ L [ σ ]ᴿ) (A [ σ ∘ᵛ pRᵛ {K = L [ σ ]ᴿ} ]ᵛᵀ)) (e' : ⌊ v' ⌋ᵗ ≡ ⌊ u ⌋ᵗ [ ⌊ σ ⌋ˢ ] refl)
    (agree' : ∀ Ψ (δ : Subᵛ (yoᵛ Ψ) Δ) (a : Everywhere (K [ σ ∘ᵛ δ ]ᴿ)) (b : Everywhere (L [ σ ∘ᵛ δ ]ᴿ)) → u [ _,Rᵛ_ {K = K} (σ ∘ᵛ δ) a ]ᵛ refl ≡ω v' [ _,Rᵛ_ {K = L [ σ ]ᴿ} δ b ]ᵛ refl)
    (h : v [ _↑Rᵛ {K = L} σ ]ᵛ refl ≡ω v') where
  private
    module Here = Both A K L u v e agree
    module After = Both (A [ σ ]ᵛᵀ) (K [ σ ]ᴿ) (L [ σ ]ᴿ) (u [ _↑Rᵛ {K = K} σ ]ᵛ refl) v' e' agree'

  both-moved : Here.both-terms [ _↑Rᵛ {K = K ∪ᴿ L} σ ]ᵛ refl ≡ω After.both-terms
  both-moved = equal-in-region (A [ σ ]ᵛᵀ) (K [ σ ]ᴿ ∪ᴿ L [ σ ]ᴿ) _ _ (trans (cong (_[ ⌊ σ ⌋ˢ ] refl) Here.syn-both) (sym After.syn-both)) λ Ψ δ k → at-cube Ψ δ k (whether (inside? (K [ σ ∘ᵛ δ ]ᴿ)))
    where
    at-cube : ∀ Ψ (δ : Subᵛ (yoᵛ Ψ) Δ) k → Whether (inside? (K [ σ ∘ᵛ δ ]ᴿ)) → Here.both-terms [ _,Rᵛ_ {K = K ∪ᴿ L} (σ ∘ᵛ δ) k ]ᵛ refl ≡ω After.both-terms [ _,Rᵛ_ {K = K [ σ ]ᴿ ∪ᴿ L [ σ ]ᴿ} δ k ]ᵛ refl
    at-cube Ψ δ k (it-is f) = transω (Here.both-first (σ ∘ᵛ δ) k a) (symω (After.both-first δ k a))
      where
      a : Everywhere (K [ σ ∘ᵛ δ ]ᴿ)
      a = everywhere {K = K [ σ ∘ᵛ δ ]ᴿ} f
    at-cube Ψ δ k (it-is-not n) = transω (Here.both-second (σ ∘ᵛ δ) k b) (transω (congω (λ w → w [ _,Rᵛ_ {K = L [ σ ]ᴿ} δ b ]ᵛ refl) h) (symω (After.both-second δ k b)))
      where
      b : Everywhere (L [ σ ∘ᵛ δ ]ᴿ)
      b = everywhere {K = L [ σ ∘ᵛ δ ]ᴿ} (from-or n (here-inside {K = K [ σ ∘ᵛ δ ]ᴿ ∪ᴿ L [ σ ∘ᵛ δ ]ᴿ} k))
