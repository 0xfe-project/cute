import Cubes.Decisions

module Valued.UnknownMoves (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Cubes.Base Variables
open import Cubes.Forms
open import Cubes.Kan Variables hiding (sides)
open import Cubes.KanTypes Variables
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Regions Variables
open import Valued.LineRegions Variables decisions
open import Valued.Moves Variables
open import Valued.Joins Variables using (sides-startᵛ; sides-finishᵛ; moved-terms; same-terms)
open import Valued.Cubes Variables
open import Valued.CubeLines Variables
open import Valued.Operations Variables
open import Valued.Kept Variables decisions
open import Valued.Lines Variables decisions
open import Valued.StayingLines Variables decisions
open import Valued.PartlyKnown Variables
open import Valued.UnknownTerms Variables
open import Valued.UnknownOperations Variables decisions hiding (completed-reached)
open import Valued.UnknownLine Variables decisions using (along-line; Unchangingᵖ; unchangingᵖ; module Carry-unknown; carried-moved)

known-same-of : {P Q : Partlyᵛ Γᵛ i} → P ≡ω Q → (f : Everywhere (where-known P)) (f' : Everywhere (where-known Q)) → known-of P f ≡ω known-of Q f'
known-same-of refl f f' = refl

moved-partly : (P : Partlyᵛ Γᵛ i) (σ : Subᵛ Δᵛ Γᵛ) (τ : Subᵛ Θᵛ Δᵛ) → P [ σ ]ᴾᵛ [ τ ]ᴾᵛ ≡ω P [ σ ∘ᵛ τ ]ᴾᵛ
moved-partly P σ τ = refl

-- A line of partly known types stays the same if the known types do, where the whole line is known,
-- and otherwise if it is the same as its start.
Stayᵖ : (h : Partlyᵛ (yoᵛ (Φ +)) i) → Known? h → Prop
Stayᵖ {Φ = Φ} h (it-is w) = still (movesᵛ (known-here h w)) Φ id
Stayᵖ h (it-is-not n) = h ≡ω h [ onᵛ at-start ]ᴾᵛ

-- What follows from it for the type itself
record Keptᵖ {Φ : Cube} {i : Nat} (h : Partlyᵛ (yoᵛ (Φ +)) i) : Propω where
  constructor keptᵖ
  field
    unknown-same : Unknownᵛ h ≡ω Unknownᵛ (h [ onᵛ at-start ]ᴾᵛ)
    knowns-same : (w : Everywhere (where-known h)) (w' : Everywhere (where-known h [ onᵛ at-start ]ᴿ)) → known-of h w ≡ω known-of (h [ onᵛ at-start ]ᴾᵛ) w'
open Keptᵖ public

still-inside : (h : Partlyᵛ (yoᵛ Ψ) i) → Known-at h → (δ : Φ ⇒ Ψ) → Everywhere (where-known h [ onᵛ {yoᵛ Φ} {Ψ} δ ]ᴿ)
still-inside {Φ = Φ} h w δ = everywhere-at {K = where-known h} (everywhere {K = where-known h} w) (onᵛ {yoᵛ Φ} δ)

kept-stay : (h : Partlyᵛ (yoᵛ (Φ +)) i) (d : Known? h) → Stayᵖ h d → Keptᵖ h
kept-stay {Φ = Φ} h (it-is w) s = keptᵖ
  (transω (Unknown-reachedᵛ h (everywhere {K = where-known h} w)) (transω (same-types-of e) (symω (Unknown-reachedᵛ (h [ onᵛ at-start ]ᴾᵛ) (still-inside h w at-start)))))
  (λ w₁ w' → e)
  where
  e : known-here h w ≡ω known-of (h [ onᵛ at-start ]ᴾᵛ) (still-inside h w at-start)
  e = still-same-type (known-here h w) Φ id s
kept-stay h (it-is-not n) s = keptᵖ (congω Unknownᵛ s) (known-same-of s)

stay-same : (h : Partlyᵛ (yoᵛ (Φ +)) i) → h ≡ω h [ onᵛ at-start ]ᴾᵛ → (d : Known? h) → Stayᵖ h d
stay-same {Φ = Φ} h e (it-is w) = same-type-still (known-here h w) Φ id (known-same-of e (everywhere {K = where-known h} w) (still-inside h w at-start))
stay-same h e (it-is-not n) = e

line-shift : (h : Partlyᵛ (yoᵛ (Φ +)) i) → h ≡ω h [ onᵛ at-start ]ᴾᵛ → (δ : Φ' ⇒ Φ) (k : Int (cube (Φ' +))) →
  h [ onᵛ {yoᵛ (Φ' +)} {Φ +} ((δ ∘ pI) ,I k) ]ᴾᵛ ≡ω h [ onᵛ {yoᵛ (Φ' +)} {Φ +} ((δ ∘ pI) ,I start) ]ᴾᵛ
line-shift {Φ = Φ} {Φ' = Φ'} h s δ k = transω (congω (_[ onᵛ {yoᵛ (Φ' +)} {Φ +} ((δ ∘ pI) ,I k) ]ᴾᵛ) s) (moved-partly h (onᵛ {yoᵛ (Φ +)} {Φ +} at-start) (onᵛ {yoᵛ (Φ' +)} {Φ +} ((δ ∘ pI) ,I k)))

stay-shift : (h : Partlyᵛ (yoᵛ (Φ +)) i) (d : Known? h) → Stayᵖ h d → (δ : Φ' ⇒ Φ) (k : Int (cube (Φ' +))) (d' : Known? (h [ onᵛ {yoᵛ (Φ' +)} {Φ +} ((δ ∘ pI) ,I k) ]ᴾᵛ)) → Stayᵖ (h [ onᵛ {yoᵛ (Φ' +)} {Φ +} ((δ ∘ pI) ,I k) ]ᴾᵛ) d'
stay-shift {Φ = Φ} {Φ' = Φ'} h (it-is w) s δ k (it-is w') =
  still-along (moves-∥ (known-here h w) ((δ ∘ pI) ,I k)) id (still-shift (movesᵛ (known-here h w)) Φ id s Φ' δ k)
stay-shift h (it-is w) s δ k (it-is-not n) = nothing (n (still-known h w ((δ ∘ pI) ,I k)))
stay-shift {Φ = Φ} {Φ' = Φ'} h (it-is-not n) s δ k d' = stay-same (h [ onᵛ {yoᵛ (Φ' +)} {Φ +} ((δ ∘ pI) ,I k) ]ᴾᵛ)
  (transω (line-shift h s δ k) (transω (symω (line-shift h s δ (k [ at-start ]I))) (symω (moved-partly h (onᵛ {yoᵛ (Φ' +)} {Φ +} ((δ ∘ pI) ,I k)) (onᵛ {yoᵛ (Φ' +)} {Φ' +} at-start))))) d'

-- A line of partly known types stays the same where r is reached if it does so over every cube.
module _ {Φ : Cube} {i : Nat} (h : Partlyᵛ (yoᵛ (Φ +)) i) (r : Int (cube Φ))
    (s : ∀ Φ' (δ : Φ' ⇒ Φ) → r [ δ ]I ≡ finish → Keptᵖ (h [ onᵛ {yoᵛ (Φ' +)} {Φ +} (δ ↑I) ]ᴾᵛ)) where
  private
    l : Partlyᵛ (yoᵛ Φ ▷Iᵛ) i
    l = h [ onᵛ {yoᵛ Φ ▷Iᵛ} {Φ +} id ]ᴾᵛ

    O : Regionᵛ (yoᵛ Φ)
    O = alwaysᴿ (where-known l)

    kinds : ∀ Φ' (δ : Φ' ⇒ Φ) → r [ δ ]I ≡ finish → Unknownᵛ h [ onᵛ {yoᵛ (Φ' +)} {Φ +} (δ ↑I) ]ᵛᵀ ≡ω Unknownᵛ h [ onᵛ {yoᵛ (Φ' +)} {Φ +} ((δ ∘ pI) ,I start) ]ᵛᵀ
    kinds Φ' δ f = unknown-same (s Φ' δ f)

    inside-at : ∀ Φ' (δ : Φ' ⇒ Φ) → Everywhere (O [ onᵛ {yoᵛ Φ'} {Φ} δ ]ᴿ) → (k : Int (cube (Φ' +))) → Everywhere (where-known h [ onᵛ {yoᵛ (Φ' +)} {Φ +} ((δ ∘ pI) ,I k) ]ᴿ)
    inside-at Φ' δ w k = everywhere-at {K = where-known l [ onᵛ {yoᵛ Φ'} {Φ} δ ↑Iᵛ ]ᴿ} (every-place {K = where-known l [ onᵛ {yoᵛ Φ'} {Φ} δ ↑Iᵛ ]ᴿ} w) (onᵛ {yoᵛ (Φ' +)} {Φ'} pI ,Iᵛ k)

  stays-unchanging : Unchangingᵖ l r
  stays-unchanging = unchangingᵖ (λ σ f → line-stays (Unknownᵛ h) r kinds σ f finish start)
    (region-types-stay O r (along-line l) (λ Φ' δ w f → knowns-same (s Φ' δ f) (inside-at Φ' δ w qI) (inside-at Φ' δ w start)) (plain-line (Unknownᵛ h) r kinds))

-- A partly known type is built like the known type where it is known.
Builtᵖ : (h : Partlyᵛ (yoᵛ Φ) i) → Known? h → Form (cube Φ) i
Builtᵖ {Φ = Φ} h (it-is w) = form (movesᵛ (known-here h w)) Φ id
Builtᵖ h (it-is-not n) = unknown

-- The type over a cube, with its operations
module _ {Ψ : Cube} {i : Nat} (P : Partlyᵛ (yoᵛ Ψ) i) where
  Stays-at : ∀ Φ → (Φ +) ⇒ Ψ → Prop
  Stays-at Φ ρ = Stayᵖ (P [ onᵛ {yoᵛ (Φ +)} ρ ]ᴾᵛ) (known? (P [ onᵛ {yoᵛ (Φ +)} ρ ]ᴾᵛ))

  line-unchanging : ∀ Φ ρ r → (∀ Φ' (δ : Φ' ⇒ Φ) → r [ δ ]I ≡ finish → Stays-at Φ' (ρ ∘ (δ ↑I))) → Unchangingᵖ (P [ onᵛ {yoᵛ Φ ▷Iᵛ} ρ ]ᴾᵛ) r
  line-unchanging Φ ρ r h = stays-unchanging (P [ onᵛ {yoᵛ (Φ +)} ρ ]ᴾᵛ) r λ Φ' δ f → kept-stay (P [ onᵛ {yoᵛ (Φ' +)} (ρ ∘ (δ ↑I)) ]ᴾᵛ) (whether _) (h Φ' δ f)

  unknown-operations : Operations (Unknownᵛ P)
  built unknown-operations Φ ρ = Builtᵖ (P [ onᵛ {yoᵛ Φ} ρ ]ᴾᵛ) (whether _)
  stays unknown-operations = Stays-at
  stays-shift unknown-operations Φ ρ s Φ' δ k = stay-shift (P [ onᵛ {yoᵛ (Φ +)} ρ ]ᴾᵛ) (whether _) s δ k (whether _)
  stays-const unknown-operations Φ ρ = stay-same (P [ onᵛ {yoᵛ (Φ +)} (ρ ∘ pI) ]ᴾᵛ) refl (whether _)
  stays-type unknown-operations Φ ρ s = unknown-same (kept-stay (P [ onᵛ {yoᵛ (Φ +)} ρ ]ᴾᵛ) (whether _) s)
  carriedᵒ unknown-operations Φ ρ r h t = Carry-unknown.carried (P [ onᵛ {yoᵛ Φ ▷Iᵛ} ρ ]ᴾᵛ) r (line-unchanging Φ ρ r h) t
  carried-syn unknown-operations Φ ρ r h t c = Carry-unknown.syn-carried (P [ onᵛ {yoᵛ Φ ▷Iᵛ} ρ ]ᴾᵛ) r (line-unchanging Φ ρ r h) t c
  carried-shift unknown-operations Φ ρ r h t Φ' δ = carried-moved (P [ onᵛ {yoᵛ Φ ▷Iᵛ} ρ ]ᴾᵛ) r (line-unchanging Φ ρ r h) t (onᵛ δ)
  carried-reached unknown-operations Φ ρ r h t f e = Carry-unknown.carried-reached (P [ onᵛ {yoᵛ Φ ▷Iᵛ} ρ ]ᴾᵛ) r (line-unchanging Φ ρ r h) t f
  joinedᵒ unknown-operations Φ ρ {r} {s} c u a b = Join-unknown.joined (P [ onᵛ ρ ]ᴾᵛ) {r} {s} c u a b
  joined-syn unknown-operations Φ ρ {r} {s} c u a b b' = Join-unknown.syn-joined (P [ onᵛ ρ ]ᴾᵛ) {r} {s} c u a b
  joined-shift unknown-operations Φ ρ {r} {s} c u a b Φ' δ b' = joined-moved (P [ onᵛ ρ ]ᴾᵛ) {r} {s} c u a b (onᵛ δ) b'
  joined-reached unknown-operations Φ ρ {r} {s} c u a b f = Join-unknown.joined-reached (P [ onᵛ ρ ]ᴾᵛ) {r} {s} c u a b f
  completedᵒ unknown-operations v Φ ρ K u = completed v (P [ onᵛ ρ ]ᴾᵛ) K u
  completed-syn unknown-operations v Φ ρ K u = syn-completed v (P [ onᵛ ρ ]ᴾᵛ) K u
  completed-shift unknown-operations v Φ ρ K u Φ' δ = completed-moved v (P [ onᵛ ρ ]ᴾᵛ) K u (onᵛ δ)
  completed-reached unknown-operations v Φ ρ K u f = Complete-unknown.completed-reached v (P [ onᵛ ρ ]ᴾᵛ) K u f
