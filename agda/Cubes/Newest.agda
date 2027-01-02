module Cubes.Newest (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Paths
open import Model.Sorts using (Σω; fst; snd; _,_; fstω)
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Cubes.Points Variables

-- Looking at the newest place of a path that does not depend on it gives the point at that place.
module _ {Γᴹ : Conᴹ Γ} {A : Ty (Γ ▷I) i} {Aᴹ : Tyᴹ (Γᴹ ▷Iᴹ) i A} {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)}
  {xᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ) x} {yᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ) y} {t : Tm Γ (Path A x y)} (tᴹ : Tmᴹ Γᴹ (Pathᶜ {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ) t)
  (e : (Pathᶜ {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ) [ pIᴹ ]Tᴹ is Pathᶜ {Γᴹ = Γᴹ ▷Iᴹ} {A [ pI ↑I ]T} (Aᴹ [ upI pIᴹ ]Tᴹ) {x [ pI ] refl} {y [ pI ] refl} (xᴹ [ pIᴹ ]ᴹ refl) (yᴹ [ pIᴹ ]ᴹ refl)) (d : Aᴹ is Aᴹ [ upI pIᴹ ]Tᴹ [ oneI qIᴹ ]Tᴹ) where

  newest-point : Tmᴹ (Γᴹ ▷Iᴹ) Aᴹ (point (t [ pI ] refl) refl qI refl)
  newest-point = point-of {Aᴹ = Aᴹ [ upI pIᴹ ]Tᴹ} {xᴹ = xᴹ [ pIᴹ ]ᴹ refl} {yᴹ = yᴹ [ pIᴹ ]ᴹ refl} {t = t [ pI ] refl} {Cᴹ = (Pathᶜ {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ) [ pIᴹ ]Tᴹ} {Dᴹ = Aᴹ} {r = qI}
    (tᴹ [ pIᴹ ]ᴹ refl) e qIᴹ d

  looked : ∀ Φ γ (z : Elem Γᴹ Φ γ) r → of Aᴹ Φ (γ ,I r) (wholeI z r) (spot {A = A} {x} {y} γ (t [ γ ] refl) r)
  looked Φ γ z r = look {Aᴹ = Aᴹ [ upI pIᴹ ]Tᴹ} {xᴹ = xᴹ [ pIᴹ ]ᴹ refl} {yᴹ = yᴹ [ pIᴹ ]ᴹ refl} {Cᴹ = (Pathᶜ {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ) [ pIᴹ ]Tᴹ}
    e Φ (γ ,I r) (wholeI z r) (t [ γ ] refl) (value tᴹ Φ γ z) r

  looked-points : ∀ Φ γ (z : Elem Γᴹ Φ γ) r → looked Φ γ z r ≡ points (value tᴹ Φ γ z) Φ id r
  looked-points Φ γ z r = refl

  opaque
    unfolding point-of

    newest-looked : ∀ Φ γ (z : Elem Γᴹ Φ γ) r → value newest-point Φ (γ ,I r) (wholeI z r) ≡ looked Φ γ z r
    newest-looked Φ γ z r = cast-says {Aᴹ = Aᴹ [ upI pIᴹ ]Tᴹ [ oneI qIᴹ ]Tᴹ} {Bᴹ = Aᴹ} d Φ (γ ,I r) (wholeI z r) (spot {A = A} {x} {y} γ (t [ γ ] refl) r) (looked Φ γ z r)

  newest-points : ∀ Φ γ (z : Elem Γᴹ Φ γ) r → value newest-point Φ (γ ,I r) (wholeI z r) ≡ points (value tᴹ Φ γ z) Φ id r
  newest-points Φ γ z r = trans (newest-looked Φ γ z r) (looked-points Φ γ z r)
