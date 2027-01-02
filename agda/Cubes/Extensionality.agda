module Cubes.Extensionality (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Paths
open import Model.Sorts using (Σω; fst; snd; _,_; fstω)
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Cubes.Points Variables
open import Cubes.Newest Variables

-- The path through all points of a path is that path.
module _ {Γᴹ : Conᴹ Γ} {A : Ty (Γ ▷I) i} {Aᴹ : Tyᴹ (Γᴹ ▷Iᴹ) i A} {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)}
  {xᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ) x} {yᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ) y} {t : Tm Γ (Path A x y)} (tᴹ : Tmᴹ Γᴹ (Pathᶜ {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ) t)
  (e : (Pathᶜ {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ) [ pIᴹ ]Tᴹ is Pathᶜ {Γᴹ = Γᴹ ▷Iᴹ} {A [ pI ↑I ]T} (Aᴹ [ upI pIᴹ ]Tᴹ) {x [ pI ] refl} {y [ pI ] refl} (xᴹ [ pIᴹ ]ᴹ refl) (yᴹ [ pIᴹ ]ᴹ refl)) (d : Aᴹ is Aᴹ [ upI pIᴹ ]Tᴹ [ oneI qIᴹ ]Tᴹ) where

  last-point : Tmᴹ (Γᴹ ▷Iᴹ) Aᴹ (point (t [ pI ] refl) refl qI refl)
  last-point = newest-point {Aᴹ = Aᴹ} {xᴹ = xᴹ} {yᴹ} tᴹ e d

  kept : ∀ Φ γ (z : Elem Γᴹ Φ γ) r →
    carry₀ (λ v _ → of Aᴹ Φ (γ ,I r) (wholeI z r) v) (value last-point Φ (γ ,I r) (wholeI z r)) (cong (λ t → spot {A = A} {x} {y} γ (t [ γ ] refl) r) (Pathη {t = t}))
      ≡ value last-point Φ (γ ,I r) (wholeI z r)
  kept Φ γ z r = refl

  module _
    (a : _≡ω_ {A = Σω (Tm Γ (A [ ⟨ start ⟩I ]T)) (Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ))} (_ , last-point [ oneI startᴹ ]ᴹ refl) (x , xᴹ))
    (b : _≡ω_ {A = Σω (Tm Γ (A [ ⟨ finish ⟩I ]T)) (Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ))} (_ , last-point [ oneI finishᴹ ]ᴹ refl) (y , yᴹ)) where

    through-newest : _≡ω_ {A = Σω (Tm Γ (Path A x y)) (Tmᴹ Γᴹ (Pathᶜ {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ))}
      (_ , along-of {Aᴹ = Aᴹ} {xᴹ = xᴹ} {yᴹ} {t = point (t [ pI ] refl) refl qI refl} last-point {Cᴹ = Pathᶜ {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ} a b refl) (t , tᴹ)
    through-newest = through-points {Aᴹ = Aᴹ} {xᴹ = xᴹ} {yᴹ} {u = point (t [ pI ] refl) refl qI refl} last-point a b tᴹ Pathη λ Φ γ z r → trans (kept Φ γ z r) (newest-points {Aᴹ = Aᴹ} {xᴹ = xᴹ} {yᴹ} tᴹ e d Φ γ z r)
