import Cubes.Decisions

module Valued.GluedMoves (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Agda.Primitive using (Propω)
open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Always
open import Syntax.Kan
open import Terms.Gluing using (Gluing)
open import Syntax.Glued
open import Terms.EndsCovered Variables decisions using (unchanging-type)
open import Terms.GluedLine using (unchanged-glued; top-equal)
open import Cubes.Base Variables
open import Cubes.Kan Variables hiding (sides)
open import Cubes.KanTypes Variables
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Cubes Variables
open import Valued.CubeLines Variables
open import Valued.Kinds Variables
open import Valued.Points Variables decisions
open import Valued.Lines Variables decisions
open import Valued.Kept Variables decisions
open import Valued.Gluings Variables decisions
open import Valued.GluedType Variables decisions
open import Valued.GluedLine Variables decisions
open import Valued.StayingLines Variables decisions public
open Decisions decisions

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

line-shift : (h : Gluingᵛ (yoᵛ (Φ +)) i) → h ≡ω h [ onᵛ at-start ]ᴳᵛ → (δ : Φ' ⇒ Φ) (k : Int (cube (Φ' +))) →
  h [ onᵛ {yoᵛ (Φ' +)} {Φ +} ((δ ∘ pI) ,I k) ]ᴳᵛ ≡ω h [ onᵛ {yoᵛ (Φ' +)} {Φ +} ((δ ∘ pI) ,I start) ]ᴳᵛ
line-shift {Φ = Φ} {Φ' = Φ'} h s δ k = transω (congω (_[ onᵛ {yoᵛ (Φ' +)} {Φ +} ((δ ∘ pI) ,I k) ]ᴳᵛ) s) (moved-gluing h (onᵛ {yoᵛ (Φ +)} {Φ +} at-start) (onᵛ {yoᵛ (Φ' +)} {Φ +} ((δ ∘ pI) ,I k)))

stay-shift : (h : Gluingᵛ (yoᵛ (Φ +)) i) (d : Reached? (faceᵛ h)) → Stayᴳ h d → (δ : Φ' ⇒ Φ) (k : Int (cube (Φ' +))) (d' : Reached? (faceᵛ h [ (δ ∘ pI) ,I k ]I)) → Stayᴳ (h [ onᵛ {yoᵛ (Φ' +)} {Φ +} ((δ ∘ pI) ,I k) ]ᴳᵛ) d'
stay-shift {Φ = Φ} {Φ' = Φ'} h (is-reached w) s δ k (is-reached w') =
  still-along (moves-∥ (top-ofᵛ h w) ((δ ∘ pI) ,I k)) id (still-shift (movesᵛ (top-ofᵛ h w)) Φ id s Φ' δ k)
stay-shift h (is-reached w) s δ k (not-reached n) = nothing (n (cong (_[ (δ ∘ pI) ,I k ]I) w))
stay-shift {Φ = Φ} {Φ' = Φ'} h (not-reached n) s δ k d' = stay-same (h [ onᵛ {yoᵛ (Φ' +)} {Φ +} ((δ ∘ pI) ,I k) ]ᴳᵛ)
  (transω (line-shift h s δ k) (transω (symω (line-shift h s δ (k [ at-start ]I))) (symω (moved-gluing h (onᵛ {yoᵛ (Φ' +)} {Φ +} ((δ ∘ pI) ,I k)) (onᵛ {yoᵛ (Φ' +)} {Φ' +} at-start))))) d'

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
