import Cubes.Decisions

module Valued.StayingLines (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Agda.Primitive using (Propω)
open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Terms.EndsCovered Variables decisions using (unchanging-type)
open import Cubes.Base Variables
open import Cubes.Kan Variables hiding (sides)
open import Cubes.KanTypes Variables
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Regions Variables
open import Valued.Moves Variables
open import Valued.Cubes Variables
open import Valued.CubeLines Variables
open import Valued.Kinds Variables
open import Valued.Points Variables decisions
open import Valued.Lines Variables decisions
open import Valued.Kept Variables decisions

-- A line of a cube, at its start everywhere
at-start : ∀ {Φ} → (Φ +) ⇒ (Φ +)
at-start = ⟨ start ⟩I ∘ pI

same-types-of : {A B : Kan Γᵛ i} → A ≡ω B → type-of A ≡ω type-of B
same-types-of refl = refl

nothing : {P : Prop} → ⊥ᵖ → P
nothing ()

-- A line of types stays the same where r is reached if it does so over every cube.
module _ {Φ : Cube} {i : Nat} (G : Tyᵛ (yoᵛ (Φ +)) i) (r : Int (cube Φ))
    (s : ∀ Φ' (δ : Φ' ⇒ Φ) → r [ δ ]I ≡ finish → G [ onᵛ {yoᵛ (Φ' +)} {Φ +} (δ ↑I) ]ᵛᵀ ≡ω G [ onᵛ {yoᵛ (Φ' +)} {Φ +} ((δ ∘ pI) ,I start) ]ᵛᵀ) where
  plain-line : Unchanging ⌊ G ⌋ᵀ r
  plain-line = unchanging-type Φ r ⌊ G ⌋ᵀ λ Φ' δ f → same-kindᵛ (s Φ' δ f)

  line-stays : ∀ {Δ} (σ : Subᵛ Δ (yoᵛ Φ)) → r [ ⌊ σ ⌋ˢ ]I ≡ finish → (j k : Int ⌊ Δ ⌋) → G [ onᵛ {Δ} {Φ +} (⌊ σ ⌋ˢ ,I j) ]ᵛᵀ ≡ω G [ onᵛ {Δ} {Φ +} (⌊ σ ⌋ˢ ,I k) ]ᵛᵀ
  line-stays {Δ} σ f j k = types-equalᵛ (trans (cong (_[ (⌊ σ ⌋ˢ ,F f) ,I j ]T) plain-line) (sym (cong (_[ (⌊ σ ⌋ˢ ,F f) ,I k ]T) plain-line))) λ Φ' τ →
    transω (at-place τ j) (symω (at-place τ k))
    where
    at-place : ∀ {Φ'} (τ : Subᵛ (yoᵛ Φ') Δ) (j : Int ⌊ Δ ⌋) → G [ onᵛ {yoᵛ Φ'} {Φ +} ((⌊ σ ⌋ˢ ∘ ⌊ τ ⌋ˢ) ,I (j [ ⌊ τ ⌋ˢ ]I)) ]ᵛᵀ ≡ω G [ onᵛ {yoᵛ Φ'} {Φ +} ((⌊ σ ⌋ˢ ∘ ⌊ τ ⌋ˢ) ,I start) ]ᵛᵀ
    at-place {Φ'} τ j = congω (_[ onᵛ {yoᵛ Φ'} {Φ' +} ⟨ j [ ⌊ τ ⌋ˢ ]I ⟩I ]ᵛᵀ) (s Φ' (⌊ σ ⌋ˢ ∘ ⌊ τ ⌋ˢ) (cong (_[ ⌊ τ ⌋ˢ ]I) f))

-- The same for a line of types on a face, with its operations
module _ {Φ : Cube} {i : Nat} (o r : Int (cube Φ)) (T : Kan (yoᵛ Φ ▷Fᵛ o ▷Iᵛ) i) (plain : Unchanging ⌊ type-of T ⌋ᵀ (r [ pF ]I))
    (s : ∀ Φ' (δ : Φ' ⇒ Φ) (w : o [ δ ]I ≡ finish) → r [ δ ]I ≡ finish →
      T [ _,Fᵛ_ {r = o} (onᵛ {yoᵛ Φ'} {Φ} δ) w ∘ᵛ onᵛ {yoᵛ (Φ' +)} {Φ'} pI ,Iᵛ qI ]ᴷᵛ ≡ω T [ _,Fᵛ_ {r = o} (onᵛ {yoᵛ Φ'} {Φ} δ) w ∘ᵛ onᵛ {yoᵛ (Φ' +)} {Φ'} pI ,Iᵛ start ]ᴷᵛ) where
  types-stay : Unchangingᵛ T (r [ pF ]I)
  types-stay = kans-equal plain λ Φ' γ x → at-cube (fromᵛ x)
    where
    at-cube : ∀ {Φ'} (σ : Subᵛ (yoᵛ Φ') (yoᵛ Φ ▷Fᵛ o ▷Fᵛ r [ pF ]I ▷Iᵛ)) → T [ pFᵛ {r = r [ pF ]I} ↑Iᵛ ]ᴷᵛ [ σ ]ᴷᵛ ≡ω T [ (pFᵛ {r = r [ pF ]I} ∘ᵛ pIᵛ) ,Iᵛ start ]ᴷᵛ [ σ ]ᴷᵛ
    at-cube {Φ'} σ = transω (congω (λ z → T [ z ,Iᵛ qI [ ⌊ σ ⌋ˢ ]I ]ᴷᵛ) same-place)
      (transω (congω (_[ onᵛ {yoᵛ Φ'} {Φ' +} ⟨ qI [ ⌊ σ ⌋ˢ ]I ⟩I ]ᴷᵛ) (s Φ' (pF ∘ pF ∘ pI ∘ ⌊ σ ⌋ˢ) (cong (_[ pF ∘ pI ∘ ⌊ σ ⌋ˢ ]I) on-face) (cong (_[ pI ∘ ⌊ σ ⌋ˢ ]I) on-face)))
        (symω (congω (λ z → T [ z ,Iᵛ start ]ᴷᵛ) same-place)))
      where
      place : Subᵛ (yoᵛ Φ') (yoᵛ Φ ▷Fᵛ o)
      place = pFᵛ {r = r [ pF ]I} ∘ᵛ pIᵛ ∘ᵛ σ
      same-place : place ≡ω _,Fᵛ_ {r = o} (onᵛ {yoᵛ Φ'} {Φ} (pF ∘ ⌊ place ⌋ˢ)) (cong (_[ pF ∘ pI ∘ ⌊ σ ⌋ˢ ]I) on-face)
      same-place = on-face-places place (cong (_[ pF ∘ pI ∘ ⌊ σ ⌋ˢ ]I) on-face)

-- The same for a line of types in a region
region-places : {K : Regionᵛ (yoᵛ Ψ)} (σ : Subᵛ Γᵛ (yoᵛ Ψ ▷Rᵛ K)) (w : Everywhere (K [ onᵛ {Γᵛ} {Ψ} ⌊ σ ⌋ˢ ]ᴿ)) → σ ≡ω _,Rᵛ_ {K = K} (onᵛ {Γᵛ} {Ψ} ⌊ σ ⌋ˢ) w
region-places {Ψ = Ψ} {Γᵛ} {K} σ w = with-first (on-places {Γᵛ} {Ψ} (pRᵛ {K = K} ∘ᵛ σ)) {everywhere-at {K = K [ pRᵛ {K = K} ]ᴿ} (in-region {K = K}) σ} w
  where
  with-first : ∀ {τ τ' : Subᵛ Γᵛ (yoᵛ Ψ)} → τ ≡ω τ' → {w : Everywhere (K [ τ ]ᴿ)} (w' : Everywhere (K [ τ' ]ᴿ)) → _,Rᵛ_ {K = K} τ w ≡ω _,Rᵛ_ {K = K} τ' w'
  with-first refl w' = refl

module _ {Φ : Cube} {i : Nat} (O : Regionᵛ (yoᵛ Φ)) (r : Int (cube Φ)) (T : Kan (yoᵛ Φ ▷Rᵛ O ▷Iᵛ) i)
    (s : ∀ Φ' (δ : Φ' ⇒ Φ) (w : Everywhere (O [ onᵛ {yoᵛ Φ'} {Φ} δ ]ᴿ)) → r [ δ ]I ≡ finish →
      T [ _,Rᵛ_ {K = O} (onᵛ {yoᵛ Φ'} {Φ} δ) w ∘ᵛ onᵛ {yoᵛ (Φ' +)} {Φ'} pI ,Iᵛ qI ]ᴷᵛ ≡ω T [ _,Rᵛ_ {K = O} (onᵛ {yoᵛ Φ'} {Φ} δ) w ∘ᵛ onᵛ {yoᵛ (Φ' +)} {Φ'} pI ,Iᵛ start ]ᴷᵛ)
    (plain : Unchanging ⌊ type-of T ⌋ᵀ r) where
  region-types-stay : Unchangingᵛ T r
  region-types-stay = kans-equal plain λ Φ' γ x → at-cube (fromᵛ x)
    where
    at-cube : ∀ {Φ'} (σ : Subᵛ (yoᵛ Φ') (yoᵛ Φ ▷Rᵛ O ▷Fᵛ r ▷Iᵛ)) → T [ pFᵛ {r = r} ↑Iᵛ ]ᴷᵛ [ σ ]ᴷᵛ ≡ω T [ (pFᵛ {r = r} ∘ᵛ pIᵛ) ,Iᵛ start ]ᴷᵛ [ σ ]ᴷᵛ
    at-cube {Φ'} σ = transω (congω (λ z → T [ z ,Iᵛ qI [ ⌊ σ ⌋ˢ ]I ]ᴷᵛ) same-place)
      (transω (congω (_[ onᵛ {yoᵛ Φ'} {Φ' +} ⟨ qI [ ⌊ σ ⌋ˢ ]I ⟩I ]ᴷᵛ) (s Φ' ⌊ place ⌋ˢ stays-in (cong (_[ pI ∘ ⌊ σ ⌋ˢ ]I) on-face)))
        (symω (congω (λ z → T [ z ,Iᵛ start ]ᴷᵛ) same-place)))
      where
      place : Subᵛ (yoᵛ Φ') (yoᵛ Φ ▷Rᵛ O)
      place = pFᵛ {r = r} ∘ᵛ pIᵛ ∘ᵛ σ
      over-places : ∀ {τ τ' : Subᵛ (yoᵛ Φ') (yoᵛ Φ)} → τ ≡ω τ' → Everywhere (O [ τ ]ᴿ) → Everywhere (O [ τ' ]ᴿ)
      over-places refl w = w
      stays-in : Everywhere (O [ onᵛ {yoᵛ Φ'} {Φ} ⌊ place ⌋ˢ ]ᴿ)
      stays-in = over-places (on-places {yoᵛ Φ'} {Φ} (pRᵛ {K = O} ∘ᵛ place)) (everywhere-at {K = O [ pRᵛ {K = O} ]ᴿ} (in-region {K = O}) place)
      same-place : place ≡ω _,Rᵛ_ {K = O} (onᵛ {yoᵛ Φ'} {Φ} ⌊ place ⌋ˢ) stays-in
      same-place = region-places {K = O} place stays-in
