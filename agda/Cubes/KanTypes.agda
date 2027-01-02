module Cubes.KanTypes (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Model.Sorts using (Σω; fst; snd; _,_; fstω)
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Cubes.Faces Variables using (faceᶜ; outᶜ; onto)
open import Cubes.Kan Variables
open import Cubes.Regions Variables using (covers; true)

_∥ᴷ_ : {Ψ Φ : Cube} {A : Ty (cube Ψ) i} {L : Local Ψ i A} → Moves L → (ρ : Φ ⇒ Ψ) → Moves (L ∥ ρ)
form (M ∥ᴷ ρ) Φ δ = form M Φ (ρ ∘ δ)
still (M ∥ᴷ ρ) Φ δ = still M Φ (ρ ∘ δ)
still-shift (M ∥ᴷ ρ) Φ δ = still-shift M Φ (ρ ∘ δ)
still-const (M ∥ᴷ ρ) Φ δ = still-const M Φ (ρ ∘ δ)
still-same (M ∥ᴷ ρ) Φ δ = still-same M Φ (ρ ∘ δ)
move (M ∥ᴷ ρ) Φ δ = move M Φ (ρ ∘ δ)
move-shift (M ∥ᴷ ρ) Φ δ = move-shift M Φ (ρ ∘ δ)
move-reached (M ∥ᴷ ρ) Φ δ = move-reached M Φ (ρ ∘ δ)
join (M ∥ᴷ ρ) Φ δ = join M Φ (ρ ∘ δ)
join-shift (M ∥ᴷ ρ) Φ δ = join-shift M Φ (ρ ∘ δ)
join-reached (M ∥ᴷ ρ) Φ δ = join-reached M Φ (ρ ∘ δ)
complete (M ∥ᴷ ρ) v Φ δ = complete M v Φ (ρ ∘ δ)
complete-shift (M ∥ᴷ ρ) v Φ δ = complete-shift M v Φ (ρ ∘ δ)
complete-reached (M ∥ᴷ ρ) v Φ δ = complete-reached M v Φ (ρ ∘ δ)

-- A type over a cube together with what is said about its elements and how they move
record Moving (Ψ : Cube) (i : Nat) : Set (lsuc (lev i)) where
  constructor moving
  field
    about-type : About Ψ i
    its-moves : Moves (said about-type)
open Moving public

-- Where a line of types stays the same, the elements also move in the same way.
Keeps : {Ψ : Cube} {A : Ty (cube Ψ) i} {L : Local Ψ i A} → Moves L → Prop
Keeps {A = A} {L} M = ∀ Φ ρ → still M Φ ρ → moving (about (A [ ρ ]T) (L ∥ ρ)) (M ∥ᴷ ρ) ≡ moving (about (A [ ρ ∘ ⟨ start ⟩I ∘ pI ]T) (L ∥ (ρ ∘ ⟨ start ⟩I ∘ pI))) (M ∥ᴷ (ρ ∘ ⟨ start ⟩I ∘ pI))

record Tyᴷ (Γᴹ : Conᴹ Γ) (i : Nat) (A : Ty Γ i) : Setω where
  constructor ty
  field
    raw : Tyᴹ Γᴹ i A
    moves : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) → Moves (here raw x)
    moves-shift : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) Φ (ρ : Φ ⇒ Ψ) → moves Ψ γ x ∥ᴷ ρ ≡ moves Φ (γ ∘ ρ) (x ∣ ρ)
    keeps : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) → Keeps (moves Ψ γ x)
open Tyᴷ public

_[_]ᴷ : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {A : Ty Γ i} → Tyᴷ Γᴹ i A → {σ : Sub Δ Γ} → Subᴹ Δᴹ Γᴹ σ → Tyᴷ Δᴹ i (A [ σ ]T)
raw (Aᴷ [ σᴹ ]ᴷ) = raw Aᴷ [ σᴹ ]ᶜ
moves (_[_]ᴷ Aᴷ {σ} σᴹ) Ψ γ x = moves Aᴷ Ψ (σ ∘ γ) (go σᴹ x)
moves-shift (_[_]ᴷ Aᴷ {σ} σᴹ) Ψ γ x Φ ρ = moves-shift Aᴷ Ψ (σ ∘ γ) (go σᴹ x) Φ ρ
keeps (_[_]ᴷ Aᴷ {σ} σᴹ) Ψ γ x = keeps Aᴷ Ψ (σ ∘ γ) (go σᴹ x)

-- The element of a context with a new place that runs along that place
onward : {Γᴹ : Conᴹ Γ} {Ψ : Cube} {γ : Sub (cube Ψ) Γ} → Elem Γᴹ Ψ γ → Elem (Γᴹ ▷Iᴹ) (Ψ +) (γ ↑I)
onward x = wholeI (x ∣ pI) qI

still-along : {Ψ Φ : Cube} {A : Ty (cube Ψ) i} {L : Local Ψ i A} {M N : Moves L} → M ≡ N → (ρ : (Φ +) ⇒ Ψ) → still M Φ ρ → still N Φ ρ
still-along refl ρ s = s

-- A line of types stays the same where r is reached, over every cube.
Stays : {Γᴹ : Conᴹ Γ} {A : Ty (Γ ▷I) i} → Tyᴷ (Γᴹ ▷Iᴹ) i A → Int Γ → Propω
Stays {Γ = Γ} {Γᴹ = Γᴹ} Aᴷ r = ∀ Ψ γ (x : Elem Γᴹ Ψ γ) → r [ γ ]I ≡ finish → still (moves Aᴷ (Ψ +) (γ ↑I) (onward x)) Ψ id

-- If the types are equal to those at the start, they stay the same.
stays-equal : {Γᴹ : Conᴹ Γ} {A : Ty (Γ ▷I) i} (Aᴷ : Tyᴷ (Γᴹ ▷Iᴹ) i A) (r : Int Γ) →
  _≡ω_ {A = Σω (Ty (Γ ▷F r ▷I) i) (Tyᴷ (faceᶜ Γᴹ r ▷Iᴹ) i)} (_ , Aᴷ [ upI (outᶜ {r = r}) ]ᴷ) (_ , Aᴷ [ (outᶜ {r = r} ∘ᴹ pIᴹ) ,Iᴹ startᴹ ]ᴷ) → Stays Aᴷ r
stays-equal {Γᴹ = Γᴹ} Aᴷ r E Ψ γ x f = back E (still-along (moves-shift Aᴷ Ψ (γ ,I start) (wholeI x start) (Ψ +) pI) id (still-const (moves Aᴷ Ψ (γ ,I start) (wholeI x start)) Ψ id))
  where
  back : {X Y : Σω (Ty (_ ▷F r ▷I) _) (Tyᴷ (faceᶜ Γᴹ r ▷Iᴹ) _)} → X ≡ω Y →
    still (moves (snd Y) (Ψ +) ((γ ,F f) ↑I) (onward (onto x f))) Ψ id → still (moves (snd X) (Ψ +) ((γ ,F f) ↑I) (onward (onto x f))) Ψ id
  back refl s = s

module _ {Ψ : Cube} {A : Ty (cube Ψ) i} {L : Local Ψ i A} where
  same-move : {M N : Moves L} → M ≡ N → ∀ Φ (ρ : (Φ +) ⇒ Ψ) r c h h' t tᴹ → move M Φ ρ r c h t tᴹ ≡ move N Φ ρ r c h' t tᴹ
  same-move refl Φ ρ r c h h' t tᴹ = refl

  same-base : (M : Moves L) → ∀ Φ (ρ : (Φ +) ⇒ Ψ) r c h t {tᴹ uᴹ} → tᴹ ≡ uᴹ → move M Φ ρ r c h t tᴹ ≡ move M Φ ρ r c h t uᴹ
  same-base M Φ ρ r c h t refl = refl

  same-join : {M N : Moves L} → M ≡ N → ∀ Φ (ρ : Φ ⇒ Ψ) (O : Open (L ∥ ρ)) → join M Φ ρ O ≡ join N Φ ρ O
  same-join refl Φ ρ O = refl

  same-complete : {M N : Moves L} → M ≡ N → ∀ v Φ (ρ : Φ ⇒ Ψ) t (P : Part (L ∥ ρ) t) → complete M v Φ ρ t P ≡ complete N v Φ ρ t P
  same-complete refl v Φ ρ t P = refl

-- A value for a term that is known in a region, at an element of the context
module _ {Γᴹ : Conᴹ Γ} {A : Ty Γ i} (Aᴷ : Tyᴷ Γᴹ i A) (v : Variables) {Ψ : Cube} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) (t : Tm (cube Ψ) (A [ γ ]T)) (P : Part (here (raw Aᴷ) x) t) where
  complete-at : of (raw Aᴷ) Ψ γ x t
  complete-at = complete (moves Aᴷ Ψ γ x) v Ψ id t P

  complete-at-reached : (f : covers (known-on P) Ψ id ≡ true) → complete-at ≡ known P Ψ id f
  complete-at-reached = complete-reached (moves Aᴷ Ψ γ x) v Ψ id t P

complete-at-shift : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} (Aᴷ : Tyᴷ Γᴹ i A) (v : Variables) {Ψ : Cube} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) (t : Tm (cube Ψ) (A [ γ ]T)) (P : Part (here (raw Aᴷ) x) t) →
  ∀ Φ (ρ : Φ ⇒ Ψ) → of-shift (raw Aᴷ) Ψ γ x t (complete-at Aᴷ v x t P) Φ ρ ≡ complete-at Aᴷ v (x ∣ ρ) (t [ ρ ] refl) (P ∣ᵖ ρ)
complete-at-shift Aᴷ v {Ψ} {γ} x t P Φ ρ = trans (complete-shift (moves Aᴷ Ψ γ x) v Ψ id t P Φ ρ) (same-complete (moves-shift Aᴷ Ψ γ x Φ ρ) v Φ id (t [ ρ ] refl) (P ∣ᵖ ρ))

-- Carrying a term along a line of types
module _ {Γᴹ : Conᴹ Γ} {A : Ty (Γ ▷I) i} (Aᴷ : Tyᴷ (Γᴹ ▷Iᴹ) i A) (r : Int Γ) (c : Unchanging A r) (h : Stays Aᴷ r) where

  transpᶜ : {t : Tm Γ (A [ ⟨ start ⟩I ]T)} → Tmᴹ Γᴹ (raw Aᴷ [ oneI startᴹ ]ᶜ) t → Tmᴹ Γᴹ (raw Aᴷ [ oneI finishᴹ ]ᶜ) (transp A r c t refl)
  value (transpᶜ {t} tᴹ) Ψ γ x = move (moves Aᴷ (Ψ +) (γ ↑I) (onward x)) Ψ id (r [ γ ]I) (unchanging-at {A = A} c γ) (λ Φ δ f → later Φ δ f) (t [ γ ] refl) (value tᴹ Ψ γ x)
    where
    later : ∀ Φ (δ : Φ ⇒ Ψ) → r [ γ ∘ δ ]I ≡ finish → still (moves Aᴷ (Ψ +) (γ ↑I) (onward x)) Φ (δ ↑I)
    later Φ δ f = still-along (sym (moves-shift Aᴷ (Ψ +) (γ ↑I) (onward x) (Φ +) (δ ↑I))) id (h Φ (γ ∘ δ) (x ∣ δ) f)
  value-shift (transpᶜ {t} tᴹ) Ψ γ x Φ ρ = trans (move-shift (moves Aᴷ (Ψ +) (γ ↑I) (onward x)) Ψ id (r [ γ ]I) _ _ (t [ γ ] refl) (value tᴹ Ψ γ x) Φ ρ)
    (trans (same-move (moves-shift Aᴷ (Ψ +) (γ ↑I) (onward x) (Φ +) (ρ ↑I)) Φ id (r [ γ ∘ ρ ]I) _ _ _ (t [ γ ∘ ρ ] refl) _)
      (same-base (moves Aᴷ (Φ +) ((γ ∘ ρ) ↑I) (onward (x ∣ ρ))) Φ id (r [ γ ∘ ρ ]I) _ _ (t [ γ ∘ ρ ] refl) (value-shift tᴹ Ψ γ x Φ ρ)))
