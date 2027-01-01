open import Cubes.Decisions

module Valued.GluedMoves (decisions : Decisions) where

open import Agda.Primitive using (Propω)
open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Always
open import Syntax.Kan
open import Terms.Gluing using (Gluing)
open import Syntax.Glued
open import Terms.EndsCovered decisions using (unchanging-type)
open import Terms.GluedLine using (unchanged-glued; top-equal)
open import Cubes.Base
open import Cubes.Kan hiding (sides)
open import Cubes.KanTypes
open import Valued.Contexts
open import Valued.Faces
open import Valued.Moves
open import Valued.Cubes
open import Valued.CubeLines
open import Valued.Kinds
open import Valued.Points decisions
open import Valued.Lines decisions
open import Valued.Kept decisions
open import Valued.Gluings decisions
open import Valued.GluedType decisions
open import Valued.GluedLine decisions
open Decisions decisions

at-start : ∀ {Φ} → (Φ +) ⇒ (Φ +)
at-start = ⟨ start ⟩I ∘ pI

-- A line of gluings stays the same if the line of types on the face does, where the face is reached on the whole line,
-- and otherwise if it is the same as its start.
Stayᴳ : (h : Gluingᵛ (yoᵛ (Φ +)) i) → Reached? (faceᵛ h) → Prop
Stayᴳ {Φ = Φ} h (is-reached w) = still (movesᵛ (top-ofᵛ h w)) Φ id
Stayᴳ h (not-reached n) = h ≡ω h [ onᵛ at-start ]ᴳᵛ

-- What follows from it for the glued type
record Keptᴳ {Φ : Cube} {i : Nat} (h : Gluingᵛ (yoᵛ (Φ +)) i) : Propω where
  constructor keptᴳ
  field
    kind-same : Gluedᵛ h ≡ω Gluedᵛ (h [ onᵛ at-start ]ᴳᵛ)
    tops-same : (w : faceᵛ h ≡ finish) (w' : faceᵛ h [ at-start ]I ≡ finish) → top-ofᵛ h w ≡ω top-ofᵛ (h [ onᵛ at-start ]ᴳᵛ) w'
open Keptᴳ public

same-types-of : {A B : Kan Γᵛ i} → A ≡ω B → type-of A ≡ω type-of B
same-types-of refl = refl

kept-stay : (h : Gluingᵛ (yoᵛ (Φ +)) i) (d : Reached? (faceᵛ h)) → Stayᴳ h d → Keptᴳ h
kept-stay {Φ = Φ} h (is-reached w) s = keptᴳ
  (transω (Glued-reachedᵛ h w) (transω (same-types-of e) (symω (Glued-reachedᵛ (h [ onᵛ at-start ]ᴳᵛ) (cong (_[ at-start ]I) w)))))
  (λ w₁ w' → e)
  where
  e : top-ofᵛ h w ≡ω top-ofᵛ (h [ onᵛ at-start ]ᴳᵛ) (cong (_[ at-start ]I) w)
  e = still-same-type (top-ofᵛ h w) Φ id s
kept-stay h (not-reached n) s = keptᴳ (congω Gluedᵛ s) (top-sameᵛ s)

stay-same : (h : Gluingᵛ (yoᵛ (Φ +)) i) → h ≡ω h [ onᵛ at-start ]ᴳᵛ → (d : Reached? (faceᵛ h)) → Stayᴳ h d
stay-same {Φ = Φ} h e (is-reached w) = same-type-still (top-ofᵛ h w) Φ id (top-sameᵛ e w (cong (_[ at-start ]I) w))
stay-same h e (not-reached n) = e

nothing : {P : Prop} → ⊥ᵖ → P
nothing ()

line-shift : (h : Gluingᵛ (yoᵛ (Φ +)) i) → h ≡ω h [ onᵛ at-start ]ᴳᵛ → (δ : Φ' ⇒ Φ) (k : Int (cube (Φ' +))) →
  h [ onᵛ {yoᵛ (Φ' +)} {Φ +} ((δ ∘ pI) ,I k) ]ᴳᵛ ≡ω h [ onᵛ {yoᵛ (Φ' +)} {Φ +} ((δ ∘ pI) ,I start) ]ᴳᵛ
line-shift {Φ = Φ} {Φ' = Φ'} h s δ k = transω (congω (_[ onᵛ {yoᵛ (Φ' +)} {Φ +} ((δ ∘ pI) ,I k) ]ᴳᵛ) s) (moved-gluing h (onᵛ {yoᵛ (Φ +)} {Φ +} at-start) (onᵛ {yoᵛ (Φ' +)} {Φ +} ((δ ∘ pI) ,I k)))

stay-shift : (h : Gluingᵛ (yoᵛ (Φ +)) i) (d : Reached? (faceᵛ h)) → Stayᴳ h d → (δ : Φ' ⇒ Φ) (k : Int (cube (Φ' +))) (d' : Reached? (faceᵛ h [ (δ ∘ pI) ,I k ]I)) → Stayᴳ (h [ onᵛ {yoᵛ (Φ' +)} {Φ +} ((δ ∘ pI) ,I k) ]ᴳᵛ) d'
stay-shift {Φ = Φ} {Φ' = Φ'} h (is-reached w) s δ k (is-reached w') =
  still-along (moves-∥ (top-ofᵛ h w) ((δ ∘ pI) ,I k)) id (still-shift (movesᵛ (top-ofᵛ h w)) Φ id s Φ' δ k)
stay-shift h (is-reached w) s δ k (not-reached n) = nothing (n (cong (_[ (δ ∘ pI) ,I k ]I) w))
stay-shift {Φ = Φ} {Φ' = Φ'} h (not-reached n) s δ k d' = stay-same (h [ onᵛ {yoᵛ (Φ' +)} {Φ +} ((δ ∘ pI) ,I k) ]ᴳᵛ)
  (transω (line-shift h s δ k) (transω (symω (line-shift h s δ (k [ at-start ]I))) (symω (moved-gluing h (onᵛ {yoᵛ (Φ' +)} {Φ +} ((δ ∘ pI) ,I k)) (onᵛ {yoᵛ (Φ' +)} {Φ' +} at-start))))) d'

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
-- A line of gluings stays the same where r is reached if it does so over every cube.
module _ {Φ : Cube} {i : Nat} (h : Gluingᵛ (yoᵛ (Φ +)) i) (r : Int (cube Φ))
    (s : ∀ Φ' (δ : Φ' ⇒ Φ) → r [ δ ]I ≡ finish → Keptᴳ (h [ onᵛ {yoᵛ (Φ' +)} {Φ +} (δ ↑I) ]ᴳᵛ)) where
  private
    l : Gluingᵛ (yoᵛ Φ ▷Iᵛ) i
    l = h [ onᵛ {yoᵛ Φ ▷Iᵛ} {Φ +} id ]ᴳᵛ

    kinds : ∀ Φ' (δ : Φ' ⇒ Φ) → r [ δ ]I ≡ finish → Gluedᵛ h [ onᵛ {yoᵛ (Φ' +)} {Φ +} (δ ↑I) ]ᵛᵀ ≡ω Gluedᵛ h [ onᵛ {yoᵛ (Φ' +)} {Φ +} ((δ ∘ pI) ,I start) ]ᵛᵀ
    kinds Φ' δ f = kind-same (s Φ' δ f)
  plain-stays : Unchanging (Glued ⌊ l ⌋ᴳ) r
  plain-stays = plain-line (Gluedᵛ h) r kinds
  kinds-stay : ∀ {Δ} (σ : Subᵛ Δ (yoᵛ Φ)) → r [ ⌊ σ ⌋ˢ ]I ≡ finish → (j k : Int ⌊ Δ ⌋) → Gluedᵛ (l [ σ ,Iᵛ j ]ᴳᵛ) ≡ω Gluedᵛ (l [ σ ,Iᵛ k ]ᴳᵛ)
  kinds-stay σ f j k = line-stays (Gluedᵛ h) r kinds σ f j k
  private
    o : Int (cube Φ)
    o = always (faceᵛ l)
    T : Kan (yoᵛ Φ ▷Fᵛ o ▷Iᵛ) i
    T = topᵛ l [ _,Fᵛ_ {r = faceᵛ l} (pFᵛ {r = o} ↑Iᵛ) (everywhere (faceᵛ l)) ]ᴷᵛ

  tops-stay : Unchangingᵛ T (r [ pF ]I)
  tops-stay = types-stay o r T
    (top-equal (unchanged-glued ⌊ l ⌋ᴳ r plain-stays (pF ∘ pF ∘ pI) (cong (_[ pI ]I) on-face) qI start) (cong (_[ pF ↑I ]I) (everywhere (faceᵛ l))) (cong (_[ (pF ∘ pI) ,I start ]I) (everywhere (faceᵛ l))))
    λ Φ' δ w f → tops-same (s Φ' δ f) (everywhere-at (faceᵛ l) (δ ∘ pI) (cong (_[ pI ]I) w) qI) (everywhere-at (faceᵛ l) (δ ∘ pI) (cong (_[ pI ]I) w) start)
  stays-unchanging : Unchangingᴳᵛ l r
  stays-unchanging = unchangingᴳᵛ kinds-stay tops-stay
