module Cubes.Kan (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Model.Sorts using (Σω; fst; snd; _,_; fstω)
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open import Cubes.Forms
open import Cubes.Regions Variables using (Region; covers; covers-stays; _∣ʳ_; true)
open Contexts contexts

-- A type over a cube together with what is said about its elements
record About (Ψ : Cube) (i : Nat) : Set (lsuc (lev i)) where
  constructor about
  field
    type : Ty (cube Ψ) i
    said : Local Ψ i type
open About public

moved-to : {Ψ : Cube} {X Y : About Ψ i} (e : X ≡ Y) (t : Tm (cube Ψ) (type X)) → holds (said X) Ψ id t → holds (said Y) Ψ id (t [ id ] sym (cong type e))
moved-to {Ψ = Ψ} {X} e t tᴹ = carry₀ (λ Y e → holds (said Y) Ψ id (t [ id ] sym (cong type e))) tᴹ e

-- What sides are over a cube: a value for every replacement that reaches their face
record Sides {Ψ : Cube} {A : Ty (cube Ψ) i} (L : Local Ψ i A) (s : Int (cube Ψ ▷I)) (u : Tm (cube Ψ ▷I ▷F s) (A [ pI ∘ pF ]T)) : Set (lev i) where
  constructor sides
  field
    side : ∀ Φ (ρ : Φ ⇒ Ψ +) (f : s [ ρ ]I ≡ finish) → holds L Φ (pI ∘ ρ) (u [ ρ ,F f ] refl)
    side-shift : ∀ Φ (ρ : Φ ⇒ Ψ +) (f : s [ ρ ]I ≡ finish) Φ' (ρ' : Φ' ⇒ Φ) →
      shift L Φ (pI ∘ ρ) (u [ ρ ,F f ] refl) (side Φ ρ f) Φ' ρ' ≡ side Φ' (ρ ∘ ρ') (cong (_[ ρ' ]I) f)
open Sides public

sides-at : {Ψ : Cube} {A : Ty (cube Ψ) i} {L : Local Ψ i A} {s : Int (cube Ψ ▷I)} {u : Tm (cube Ψ ▷I ▷F s) (A [ pI ∘ pF ]T)} → Sides L s u →
  ∀ Φ (ρ : Φ ⇒ Ψ) → Sides (L ∥ ρ) (s [ ρ ↑I ]I) (u [ ρ ↑I ↑F ] refl)
side (sides-at U Φ ρ) Φ' ρ' f = side U Φ' ((ρ ↑I) ∘ ρ') f
side-shift (sides-at U Φ ρ) Φ' ρ' f = side-shift U Φ' ((ρ ↑I) ∘ ρ') f

-- The sides start at the base.
Meets : {Ψ : Cube} {A : Ty (cube Ψ) i} (L : Local Ψ i A) {r : Int (cube Ψ)} {s : Int (cube Ψ ▷I)} (c : s ≡ r [ pI ]I) {u : Tm (cube Ψ ▷I ▷F s) (A [ pI ∘ pF ]T)} {a : Tm (cube Ψ) A} →
  Sides L s u → Good L a → a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl → Prop
Meets {Ψ = Ψ} L {r} {s} c {u} {a} U g b = ∀ Φ (ρ : Φ ⇒ Ψ) (f : r [ ρ ]I ≡ finish) →
  carry₀ (λ v _ → holds L Φ ρ v) (val g Φ ρ) (cong (λ v → v [ ρ ,F f ] refl) b) ≡ side U Φ (ρ ,I start) (trans (cong (_[ ρ ,I start ]I) c) f)

-- Sides and a base in a type over a cube, with what is known about them
record Open {Ψ : Cube} {A : Ty (cube Ψ) i} (L : Local Ψ i A) : Set (lev i) where
  constructor open-box
  field
    {reached} : Int (cube Ψ)
    {along-sides} : Int (cube Ψ ▷I)
    face-stays : along-sides ≡ reached [ pI ]I
    {sides-term} : Tm (cube Ψ ▷I ▷F along-sides) (A [ pI ∘ pF ]T)
    {base-term} : Tm (cube Ψ) A
    all-sides : Sides L along-sides sides-term
    base : Good L base-term
    start-agrees : base-term [ pF {r = reached} ] refl ≡ sides-term [ sides-start face-stays ] refl
    start-meets : Meets L {reached} face-stays all-sides base start-agrees
open Open public

_∣ᵒ_ : {Ψ Φ : Cube} {A : Ty (cube Ψ) i} {L : Local Ψ i A} → Open L → (ρ : Φ ⇒ Ψ) → Open (L ∥ ρ)
O ∣ᵒ ρ = open-box {reached = reached O [ ρ ]I} {along-sides O [ ρ ↑I ]I} (cong (_[ ρ ↑I ]I) (face-stays O)) {sides-term O [ ρ ↑I ↑F ] refl} {base-term O [ ρ ] refl}
  (sides-at (all-sides O) _ ρ) (base O ∣ᵍ ρ) (cong (λ v → v [ ρ ↑F ] refl) (start-agrees O)) (λ Φ' ρ' f → start-meets O Φ' (ρ ∘ ρ') f)

composed : {Ψ : Cube} {A : Ty (cube Ψ) i} {L : Local Ψ i A} → Open L → Tm (cube Ψ) A
composed {A = A} O = comp {A = A} {reached O} {along-sides O} (face-stays O) (sides-term O) (base-term O) (start-agrees O) refl

-- What is known about a term that has a value only in a region
record Part {Ψ : Cube} {A : Ty (cube Ψ) i} (L : Local Ψ i A) (t : Tm (cube Ψ) A) : Set (lev i) where
  constructor part
  field
    known-on : Region Ψ
    known : ∀ Φ (ρ : Φ ⇒ Ψ) → covers known-on Φ ρ ≡ true → holds L Φ ρ (t [ ρ ] refl)
    known-shift : ∀ Φ (ρ : Φ ⇒ Ψ) (f : covers known-on Φ ρ ≡ true) Φ' (ρ' : Φ' ⇒ Φ) → shift L Φ ρ (t [ ρ ] refl) (known Φ ρ f) Φ' ρ' ≡ known Φ' (ρ ∘ ρ') (covers-stays known-on Φ ρ f Φ' ρ')
open Part public

_∣ᵖ_ : {Ψ Φ : Cube} {A : Ty (cube Ψ) i} {L : Local Ψ i A} {t : Tm (cube Ψ) A} → Part L t → (ρ : Φ ⇒ Ψ) → Part (L ∥ ρ) (t [ ρ ] refl)
P ∣ᵖ ρ = part (known-on P ∣ʳ ρ) (λ Φ' ρ' f → known P Φ' (ρ ∘ ρ') f) (λ Φ' ρ' f → known-shift P Φ' (ρ ∘ ρ') f)

-- How a type is built, how elements are carried along lines, and how sides are composed.
-- If there are variables, every term has a value, and it is the one that is already known in a region.
record Moves {Ψ : Cube} {A : Ty (cube Ψ) i} (L : Local Ψ i A) : Set (lsuc (lev i)) where
  field
    form : ∀ Φ → Φ ⇒ Ψ → Form (cube Φ) i
    still : ∀ Φ → (Φ +) ⇒ Ψ → Prop
    still-shift : ∀ Φ ρ → still Φ ρ → ∀ Φ' (δ : Φ' ⇒ Φ) (k : Int (cube (Φ' +))) → still Φ' (ρ ∘ ((δ ∘ pI) ,I k))
    still-const : ∀ Φ (ρ : Φ ⇒ Ψ) → still Φ (ρ ∘ pI)
    still-same : ∀ Φ ρ → still Φ ρ → about (A [ ρ ]T) (L ∥ ρ) ≡ about (A [ ρ ∘ ⟨ start ⟩I ∘ pI ]T) (L ∥ (ρ ∘ ⟨ start ⟩I ∘ pI))
    move : ∀ Φ (ρ : (Φ +) ⇒ Ψ) (r : Int (cube Φ)) (c : Unchanging (A [ ρ ]T) r) (h : ∀ Φ' (δ : Φ' ⇒ Φ) → r [ δ ]I ≡ finish → still Φ' (ρ ∘ (δ ↑I)))
      (t : Tm (cube Φ) (A [ ρ ∘ ⟨ start ⟩I ]T)) → holds L Φ (ρ ∘ ⟨ start ⟩I) t → holds L Φ (ρ ∘ ⟨ finish ⟩I) (transp (A [ ρ ]T) r c t refl)
    move-shift : ∀ Φ ρ r c h t tᴹ Φ' (δ : Φ' ⇒ Φ) →
      shift L Φ (ρ ∘ ⟨ finish ⟩I) (transp (A [ ρ ]T) r c t refl) (move Φ ρ r c h t tᴹ) Φ' δ ≡
        move Φ' (ρ ∘ (δ ↑I)) (r [ δ ]I) (unchanging-at {A = A [ ρ ]T} c δ) (λ Φ'' δ' f → h Φ'' (δ ∘ δ') f) (t [ δ ] refl) (shift L Φ (ρ ∘ ⟨ start ⟩I) t tᴹ Φ' δ)
    move-reached : ∀ Φ ρ r c h t tᴹ (f : r ≡ finish) (e : A [ ρ ∘ ⟨ finish ⟩I ]T ≡ A [ ρ ∘ ⟨ start ⟩I ]T)
      (E : about (A [ ρ ∘ ⟨ start ⟩I ]T) (L ∥ (ρ ∘ ⟨ start ⟩I)) ≡ about (A [ ρ ∘ ⟨ finish ⟩I ]T) (L ∥ (ρ ∘ ⟨ finish ⟩I))) →
      carry₀ (λ v _ → holds L Φ (ρ ∘ ⟨ finish ⟩I) v) (move Φ ρ r c h t tᴹ) (transp-reached {A = A [ ρ ]T} {r} {c} {t} {d = refl} f) ≡
        moved-to {X = about (A [ ρ ∘ ⟨ start ⟩I ]T) (L ∥ (ρ ∘ ⟨ start ⟩I))} {about (A [ ρ ∘ ⟨ finish ⟩I ]T) (L ∥ (ρ ∘ ⟨ finish ⟩I))} E t tᴹ
    join : ∀ Φ (ρ : Φ ⇒ Ψ) (O : Open (L ∥ ρ)) → holds L Φ ρ (composed O)
    join-shift : ∀ Φ (ρ : Φ ⇒ Ψ) (O : Open (L ∥ ρ)) Φ' (δ : Φ' ⇒ Φ) → shift L Φ ρ (composed O) (join Φ ρ O) Φ' δ ≡ join Φ' (ρ ∘ δ) (O ∣ᵒ δ)
    join-reached : ∀ Φ (ρ : Φ ⇒ Ψ) (O : Open (L ∥ ρ)) (f : reached O ≡ finish) →
      carry₀ (λ v _ → holds L Φ ρ v) (join Φ ρ O) (comp-reached {A = A [ ρ ]T} {reached O} {along-sides O} {face-stays O} {sides-term O} {base-term O} {start-agrees O} {e = refl} f) ≡
        side (all-sides O) Φ (id ,I finish) (trans (cong (_[ id ,I finish ]I) (face-stays O)) f)
    complete : Variables → ∀ Φ (ρ : Φ ⇒ Ψ) (t : Tm (cube Φ) (A [ ρ ]T)) → Part (L ∥ ρ) t → holds L Φ ρ t
    complete-shift : ∀ v Φ (ρ : Φ ⇒ Ψ) t (P : Part (L ∥ ρ) t) Φ' (δ : Φ' ⇒ Φ) → shift L Φ ρ t (complete v Φ ρ t P) Φ' δ ≡ complete v Φ' (ρ ∘ δ) (t [ δ ] refl) (P ∣ᵖ δ)
    complete-reached : ∀ v Φ (ρ : Φ ⇒ Ψ) t (P : Part (L ∥ ρ) t) (f : covers (known-on P) Φ id ≡ true) → complete v Φ ρ t P ≡ known P Φ id f
open Moves public
