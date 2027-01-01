open import Fragment.Model.Sorts
import Fragment.Model.Substitutions as V
import Fragment.Model.Contexts as W

module Fragment.Model.Paths (S : Sorts) (K : V.Substitutions S) (L : W.Contexts S K) where

open import Equality
open import Fragment.Contexts
open import Fragment.Paths
open Sorts S
open V S
open Substitutions K
open W S K
open Contexts L
open import Fragment.Model.Lifting S K L

record PathOperations : Setω₁ where
  field
    Pathᴹ : (Aᴹ : Tyᴹ (Γᴹ ▷Iᴹ) i A) → Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ) x → Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ) y → Tyᴹ Γᴹ i (Path A x y)
    alongᴹ : {Aᴹ : Tyᴹ (Γᴹ ▷Iᴹ) i A} {xᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ) x} {yᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ) y}
      (tᴹ : Tmᴹ (Γᴹ ▷Iᴹ) Aᴹ t)
      (a : _≡ω_ {A = Σω (Tm Γ _) (Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ))} (_ , tᴹ [ oneI startᴹ ]ᴹ refl) (x , xᴹ))
      (b : _≡ω_ {A = Σω (Tm Γ _) (Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ))} (_ , tᴹ [ oneI finishᴹ ]ᴹ refl) (y , yᴹ))
      (e : Cᴹ is Pathᴹ Aᴹ xᴹ yᴹ) → Tmᴹ Γᴹ Cᴹ (along t (fstω a) (fstω b) (fstω e))
    pointᴹ : {Aᴹ : Tyᴹ (Γᴹ ▷Iᴹ) i A} {xᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ) x} {yᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ) y} →
      Tmᴹ Γᴹ Cᴹ t → (e : Cᴹ is Pathᴹ Aᴹ xᴹ yᴹ) (rᴹ : Intᴹ Γᴹ r) (d : Dᴹ is Aᴹ [ oneI rᴹ ]Tᴹ) →
      Tmᴹ Γᴹ Dᴹ (point t (fstω e) r (fstω d))

module _ (O : PathOperations) where
  open PathOperations O

  record PathLaws : Setω₁ where
    field
      Path[]ᴹ : {Aᴹ : Tyᴹ (Γᴹ ▷Iᴹ) i A} {xᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ) x} {yᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ) y}
        {σᴹ : Subᴹ Δᴹ Γᴹ σ} (a : Aᴹ [ upI σᴹ ]Tᴹ [ oneI startᴹ ]Tᴹ is Aᴹ [ oneI startᴹ ]Tᴹ [ σᴹ ]Tᴹ)
        (b : Aᴹ [ upI σᴹ ]Tᴹ [ oneI finishᴹ ]Tᴹ is Aᴹ [ oneI finishᴹ ]Tᴹ [ σᴹ ]Tᴹ) →
        Pathᴹ Aᴹ xᴹ yᴹ [ σᴹ ]Tᴹ ≡ω Pathᴹ (Aᴹ [ upI σᴹ ]Tᴹ) (xᴹ [ σᴹ ]ᴹ a) (yᴹ [ σᴹ ]ᴹ b)
      along[]ᴹ : {Aᴹ : Tyᴹ (Γᴹ ▷Iᴹ) i A} {xᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ) x} {yᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ) y}
        {tᴹ : Tmᴹ (Γᴹ ▷Iᴹ) Aᴹ t} {Cᴹ : Tyᴹ Γᴹ i C} {Xᴹ : Tyᴹ Δᴹ i X} {σᴹ : Subᴹ Δᴹ Γᴹ σ}
        (f : Aᴹ [ upI σᴹ ]Tᴹ [ oneI startᴹ ]Tᴹ is Aᴹ [ oneI startᴹ ]Tᴹ [ σᴹ ]Tᴹ)
        (g : Aᴹ [ upI σᴹ ]Tᴹ [ oneI finishᴹ ]Tᴹ is Aᴹ [ oneI finishᴹ ]Tᴹ [ σᴹ ]Tᴹ)
        (a : _≡ω_ {A = Σω (Tm Γ _) (Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ))} (_ , tᴹ [ oneI startᴹ ]ᴹ refl) (x , xᴹ))
        (b : _≡ω_ {A = Σω (Tm Γ _) (Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ))} (_ , tᴹ [ oneI finishᴹ ]ᴹ refl) (y , yᴹ))
        (a' : _≡ω_ {A = Σω (Tm Δ _) (Tmᴹ Δᴹ (Aᴹ [ upI σᴹ ]Tᴹ [ oneI startᴹ ]Tᴹ))}
          (_ , tᴹ [ upI σᴹ ]ᴹ refl [ oneI startᴹ ]ᴹ refl) (_ , xᴹ [ σᴹ ]ᴹ f))
        (b' : _≡ω_ {A = Σω (Tm Δ _) (Tmᴹ Δᴹ (Aᴹ [ upI σᴹ ]Tᴹ [ oneI finishᴹ ]Tᴹ))}
          (_ , tᴹ [ upI σᴹ ]ᴹ refl [ oneI finishᴹ ]ᴹ refl) (_ , yᴹ [ σᴹ ]ᴹ g))
        (e : Cᴹ is Pathᴹ Aᴹ xᴹ yᴹ) (e' : Xᴹ is Cᴹ [ σᴹ ]Tᴹ) (e'' : Xᴹ is Pathᴹ (Aᴹ [ upI σᴹ ]Tᴹ) (xᴹ [ σᴹ ]ᴹ f) (yᴹ [ σᴹ ]ᴹ g)) →
        alongᴹ tᴹ a b e [ σᴹ ]ᴹ e' ≡ω alongᴹ (tᴹ [ upI σᴹ ]ᴹ refl) a' b' e''
      point[]ᴹ : {Aᴹ : Tyᴹ (Γᴹ ▷Iᴹ) i A} {xᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ) x} {yᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ) y}
        {Cᴹ : Tyᴹ Γᴹ i C} {tᴹ : Tmᴹ Γᴹ Cᴹ t} {rᴹ : Intᴹ Γᴹ r} {Dᴹ : Tyᴹ Γᴹ i D} {Xᴹ : Tyᴹ Δᴹ i X} {σᴹ : Subᴹ Δᴹ Γᴹ σ}
        (f : Aᴹ [ upI σᴹ ]Tᴹ [ oneI startᴹ ]Tᴹ is Aᴹ [ oneI startᴹ ]Tᴹ [ σᴹ ]Tᴹ)
        (g : Aᴹ [ upI σᴹ ]Tᴹ [ oneI finishᴹ ]Tᴹ is Aᴹ [ oneI finishᴹ ]Tᴹ [ σᴹ ]Tᴹ)
        (e : Cᴹ is Pathᴹ Aᴹ xᴹ yᴹ) (d : Dᴹ is Aᴹ [ oneI rᴹ ]Tᴹ) (e' : Xᴹ is Dᴹ [ σᴹ ]Tᴹ)
        (e'' : Cᴹ [ σᴹ ]Tᴹ is Pathᴹ (Aᴹ [ upI σᴹ ]Tᴹ) (xᴹ [ σᴹ ]ᴹ f) (yᴹ [ σᴹ ]ᴹ g))
        (d' : Xᴹ is Aᴹ [ upI σᴹ ]Tᴹ [ oneI (rᴹ [ σᴹ ]Iᴹ) ]Tᴹ) →
        pointᴹ tᴹ e rᴹ d [ σᴹ ]ᴹ e' ≡ω pointᴹ (tᴹ [ σᴹ ]ᴹ refl) e'' (rᴹ [ σᴹ ]Iᴹ) d'
      Pathβᴹ : {Aᴹ : Tyᴹ (Γᴹ ▷Iᴹ) i A} {xᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ) x} {yᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ) y}
        {tᴹ : Tmᴹ (Γᴹ ▷Iᴹ) Aᴹ t} {Cᴹ : Tyᴹ Γᴹ i C} {rᴹ : Intᴹ Γᴹ r} {Dᴹ : Tyᴹ Γᴹ i D}
        (a : _≡ω_ {A = Σω (Tm Γ _) (Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ))} (_ , tᴹ [ oneI startᴹ ]ᴹ refl) (x , xᴹ))
        (b : _≡ω_ {A = Σω (Tm Γ _) (Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ))} (_ , tᴹ [ oneI finishᴹ ]ᴹ refl) (y , yᴹ))
        (e e' : Cᴹ is Pathᴹ Aᴹ xᴹ yᴹ) (d : Dᴹ is Aᴹ [ oneI rᴹ ]Tᴹ) →
        pointᴹ (alongᴹ tᴹ a b e) e' rᴹ d ≡ω tᴹ [ oneI rᴹ ]ᴹ d
      point-startᴹ : {Aᴹ : Tyᴹ (Γᴹ ▷Iᴹ) i A} {xᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ) x} {yᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ) y}
        {Cᴹ : Tyᴹ Γᴹ i C} {tᴹ : Tmᴹ Γᴹ Cᴹ t} {Dᴹ : Tyᴹ Γᴹ i D} (e : Cᴹ is Pathᴹ Aᴹ xᴹ yᴹ) (d : Dᴹ is Aᴹ [ oneI startᴹ ]Tᴹ)
        (d' : Dᴹ is Aᴹ [ oneI startᴹ ]Tᴹ [ idᴹ ]Tᴹ) → pointᴹ tᴹ e startᴹ d ≡ω xᴹ [ idᴹ ]ᴹ d'
      point-finishᴹ : {Aᴹ : Tyᴹ (Γᴹ ▷Iᴹ) i A} {xᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ) x} {yᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ) y}
        {Cᴹ : Tyᴹ Γᴹ i C} {tᴹ : Tmᴹ Γᴹ Cᴹ t} {Dᴹ : Tyᴹ Γᴹ i D} (e : Cᴹ is Pathᴹ Aᴹ xᴹ yᴹ) (d : Dᴹ is Aᴹ [ oneI finishᴹ ]Tᴹ)
        (d' : Dᴹ is Aᴹ [ oneI finishᴹ ]Tᴹ [ idᴹ ]Tᴹ) → pointᴹ tᴹ e finishᴹ d ≡ω yᴹ [ idᴹ ]ᴹ d'

  record PathExtensionality : Setω₁ where
    field
      Pathηᴹ : {Aᴹ : Tyᴹ (Γᴹ ▷Iᴹ) i A} {xᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ) x} {yᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ) y}
        {tᴹ : Tmᴹ Γᴹ (Pathᴹ Aᴹ xᴹ yᴹ) t}
        (f : Aᴹ [ upI pIᴹ ]Tᴹ [ oneI startᴹ ]Tᴹ is Aᴹ [ oneI startᴹ ]Tᴹ [ pIᴹ ]Tᴹ)
        (g : Aᴹ [ upI pIᴹ ]Tᴹ [ oneI finishᴹ ]Tᴹ is Aᴹ [ oneI finishᴹ ]Tᴹ [ pIᴹ ]Tᴹ)
        (e : Pathᴹ Aᴹ xᴹ yᴹ [ pIᴹ ]Tᴹ is Pathᴹ (Aᴹ [ upI pIᴹ ]Tᴹ) (xᴹ [ pIᴹ ]ᴹ f) (yᴹ [ pIᴹ ]ᴹ g))
        (d : Aᴹ is Aᴹ [ upI pIᴹ ]Tᴹ [ oneI qIᴹ ]Tᴹ)
        (a : _≡ω_ {A = Σω (Tm Γ _) (Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ))}
          (_ , pointᴹ (tᴹ [ pIᴹ ]ᴹ refl) e qIᴹ d [ oneI startᴹ ]ᴹ refl) (x , xᴹ))
        (b : _≡ω_ {A = Σω (Tm Γ _) (Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ))}
          (_ , pointᴹ (tᴹ [ pIᴹ ]ᴹ refl) e qIᴹ d [ oneI finishᴹ ]ᴹ refl) (y , yᴹ)) →
        _≡ω_ {A = Σω (Tm Γ (Path A x y)) (Tmᴹ Γᴹ (Pathᴹ Aᴹ xᴹ yᴹ))}
          (_ , alongᴹ (pointᴹ (tᴹ [ pIᴹ ]ᴹ refl) e qIᴹ d) a b refl) (t , tᴹ)

record Paths : Setω₁ where
  field
    operations : PathOperations
    laws : PathLaws operations
    extensionality : PathExtensionality operations
