module Cubes.KanJoin (Variables : Prop) where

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
open import Cubes.Faces Variables using (faceᶜ; outᶜ; onto; intoᶜ; value-of-same)
open import Cubes.Kan Variables
open import Cubes.KanTypes Variables

-- Composing sides in a type
module _ {Γᴹ : Conᴹ Γ} {A : Ty Γ i} (Aᴷ : Tyᴷ Γᴹ i A) {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) where

  startsᶜ : Subᴹ (faceᶜ Γᴹ r) (faceᶜ (Γᴹ ▷Iᴹ) s) (sides-start c)
  startsᶜ = intoᶜ {r = s} ((outᶜ {r = r}) ,Iᴹ startᴹ) (trans (cong (_[ pF ,I start ]I) c) on-face)

  module _ {u : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)} {a : Tm Γ A} (uᴹ : Tmᴹ (faceᶜ (Γᴹ ▷Iᴹ) s) (raw Aᴷ [ pIᴹ ∘ᴹ outᶜ {r = s} ]ᶜ) u) (aᴹ : Tmᴹ Γᴹ (raw Aᴷ) a)
    (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl)
    (bᴹ : _≡ω_ {A = Σω (Tm (Γ ▷F r) (A [ pF ]T)) (Tmᴹ (faceᶜ Γᴹ r) (raw Aᴷ [ outᶜ {r = r} ]ᶜ))} (_ , pulled {Aᴹ = raw Aᴷ} aᴹ (outᶜ {r = r})) (_ , pulled {Aᴹ = raw Aᴷ [ pIᴹ ∘ᴹ outᶜ {r = s} ]ᶜ} uᴹ startsᶜ)) where

    sides-over : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) → Sides (here (raw Aᴷ) x) (s [ γ ↑I ]I) (u [ γ ↑I ↑F ] refl)
    side (sides-over {Ψ} {γ} x) Φ ρ f = value uᴹ Φ (((γ ↑I) ∘ ρ) ,F f) (onto (onward x ∣ ρ) f)
    side-shift (sides-over {Ψ} {γ} x) Φ ρ f Φ' ρ' = value-shift uᴹ Φ (((γ ↑I) ∘ ρ) ,F f) (onto (onward x ∣ ρ) f) Φ' ρ'

    meets-over : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) → Meets (here (raw Aᴷ) x) {r [ γ ]I} (cong (_[ γ ↑I ]I) c) (sides-over x) (values aᴹ x) (cong (λ v → v [ γ ↑F ] refl) b)
    meets-over {Ψ} {γ} x Φ ρ f = value-of-same {Aᴹ = raw Aᴷ [ outᶜ {r = r} ]ᶜ} bᴹ Φ ((γ ∘ ρ) ,F f) (onto (x ∣ ρ) f) (cong (λ v → v [ (γ ∘ ρ) ,F f ] refl) b) refl

    problem : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) → Open (here (raw Aᴷ) x)
    problem {Ψ} {γ} x = open-box {reached = r [ γ ]I} (cong (_[ γ ↑I ]I) c) (sides-over x) (values aᴹ x) (cong (λ v → v [ γ ↑F ] refl) b) (meets-over x)

    joinᶜ : Tmᴹ Γᴹ (raw Aᴷ) (comp {A = A} {r} {s} c u a b refl)
    value joinᶜ Ψ γ x = join (moves Aᴷ Ψ γ x) Ψ id (problem x)
    value-shift joinᶜ Ψ γ x Φ ρ = trans (join-shift (moves Aᴷ Ψ γ x) Ψ id (problem x) Φ ρ) (same-join (moves-shift Aᴷ Ψ γ x Φ ρ) Φ id (problem (x ∣ ρ)))
