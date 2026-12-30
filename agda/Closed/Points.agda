module Closed.Points where

open import Equality
open import Syntax
open import Model.Sorts using (Σω; fst; snd; _,_; fstω)
open import Closed.Base
open import Closed.Contexts
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Model.Paths sorts substitutions contexts

-- A path is computable if its points are, and if its ends are the given ones.
record Line {A : Ty (◇ ▷I) i} (P : ∀ r → End r → Tm ◇ (A [ ⟨ r ⟩I ]T) → Set (lev i)) {x : Tm ◇ (A [ ⟨ start ⟩I ]T)}
  {y : Tm ◇ (A [ ⟨ finish ⟩I ]T)} (xᴹ : P start at-start x) (yᴹ : P finish at-finish y) (s : Tm ◇ (Path A x y)) : Set (lev i) where
  constructor line
  field
    points : ∀ r (rᴹ : End r) → P r rᴹ (point s refl r refl)
    from : points start at-start ≡ xᴹ
    to : points finish at-finish ≡ yᴹ
open Line

Pathᶜ : {Γᴹ : Conᴹ Γ} {A : Ty (Γ ▷I) i} (Aᴹ : Tyᴹ (Γᴹ ▷Iᴹ) i A) {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)}
  (xᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ) x) (yᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ) y) (γ : Sub ◇ Γ) (γᴹ : on Γᴹ γ)
  (s : Tm ◇ (Path A x y [ γ ]T)) → Set (lev i)
Pathᶜ {A = A} Aᴹ xᴹ yᴹ γ γᴹ = Line {A = A [ γ ↑I ]T} (λ r rᴹ → of Aᴹ (γ ,I r) (γᴹ , rᴹ)) (value xᴹ γ γᴹ) (value yᴹ γ γᴹ)

PathTy : {Γᴹ : Conᴹ Γ} {A : Ty (Γ ▷I) i} (Aᴹ : Tyᴹ (Γᴹ ▷Iᴹ) i A) {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)}
  (xᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ) x) (yᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ) y) → Tyᴹ Γᴹ i (Path A x y)
PathTy {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ = ty (Pathᶜ {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ)

along-ends : {Γᴹ : Conᴹ Γ} {A : Ty (Γ ▷I) i} {Aᴹ : Tyᴹ (Γᴹ ▷Iᴹ) i A} {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)}
  {xᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ) x} {yᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ) y} {t : Tm (Γ ▷I) A} (tᴹ : Tmᴹ (Γᴹ ▷Iᴹ) Aᴹ t)
  (a : _≡ω_ {A = Σω (Tm Γ _) (Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ))} (_ , tᴹ [ oneI startᴹ ]ᴹ refl) (x , xᴹ))
  (b : _≡ω_ {A = Σω (Tm Γ _) (Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ))} (_ , tᴹ [ oneI finishᴹ ]ᴹ refl) (y , yᴹ)) →
  Tmᴹ Γᴹ (PathTy {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ) (along {A = A} {x} {y} t (fstω a) (fstω b) refl)
along-ends {A = A} {Aᴹ} {xᴹ = xᴹ} {t = t} tᴹ a b = tm λ γ γᴹ →
  carry (λ Y b → Pathᶜ Aᴹ xᴹ (snd Y) γ γᴹ (along (t [ γ ↑I ] refl) (cong (λ x → x [ γ ] refl) (fstω a)) (cong (λ y → y [ γ ] refl) (fstω b)) refl))
    (carry (λ X a → Pathᶜ Aᴹ (snd X) (tᴹ [ oneI finishᴹ ]ᴹ refl) γ γᴹ (along (t [ γ ↑I ] refl) (cong (λ x → x [ γ ] refl) (fstω a)) refl refl))
      (line (λ r rᴹ → value tᴹ (γ ,I r) (γᴹ , rᴹ)) refl refl) a) b

opaque
  along-of : {Γᴹ : Conᴹ Γ} {A : Ty (Γ ▷I) i} {C : Ty Γ i} {Aᴹ : Tyᴹ (Γᴹ ▷Iᴹ) i A} {x : Tm Γ (A [ ⟨ start ⟩I ]T)}
    {y : Tm Γ (A [ ⟨ finish ⟩I ]T)} {xᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ) x} {yᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ) y} {t : Tm (Γ ▷I) A}
    {Cᴹ : Tyᴹ Γᴹ i C} (tᴹ : Tmᴹ (Γᴹ ▷Iᴹ) Aᴹ t)
    (a : _≡ω_ {A = Σω (Tm Γ _) (Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ))} (_ , tᴹ [ oneI startᴹ ]ᴹ refl) (x , xᴹ))
    (b : _≡ω_ {A = Σω (Tm Γ _) (Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ))} (_ , tᴹ [ oneI finishᴹ ]ᴹ refl) (y , yᴹ))
    (e : Cᴹ is (PathTy {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ)) → Tmᴹ Γᴹ Cᴹ (along t (fstω a) (fstω b) (fstω e))
  along-of {Aᴹ = Aᴹ} {xᴹ = xᴹ} {yᴹ} {t} tᴹ a b e = tm λ γ γᴹ →
    cast e γ γᴹ (along t (fstω a) (fstω b) refl [ γ ] refl) (value (along-ends {Aᴹ = Aᴹ} {xᴹ = xᴹ} {yᴹ} tᴹ a b) γ γᴹ)

opaque
  unfolding along-of

  points-along : {Γᴹ : Conᴹ Γ} {A : Ty (Γ ▷I) i} {Aᴹ : Tyᴹ (Γᴹ ▷Iᴹ) i A} {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)}
    {xᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ) x} {yᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ) y} {t : Tm (Γ ▷I) A} (tᴹ : Tmᴹ (Γᴹ ▷Iᴹ) Aᴹ t)
    (a : _≡ω_ {A = Σω (Tm Γ _) (Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ))} (_ , tᴹ [ oneI startᴹ ]ᴹ refl) (x , xᴹ))
    (b : _≡ω_ {A = Σω (Tm Γ _) (Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ))} (_ , tᴹ [ oneI finishᴹ ]ᴹ refl) (y , yᴹ)) → ∀ γ (γᴹ : on Γᴹ γ) r (rᴹ : End r) →
    points (value (along-of {Aᴹ = Aᴹ} {xᴹ = xᴹ} {yᴹ} tᴹ a b refl) γ γᴹ) r rᴹ ≡ value tᴹ (γ ,I r) (γᴹ , rᴹ)
  points-along tᴹ refl refl γ γᴹ r rᴹ = refl

point-of : {Γᴹ : Conᴹ Γ} {A : Ty (Γ ▷I) i} {C D : Ty Γ i} {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)}
  {t : Tm Γ C} {r : Int Γ} {Aᴹ : Tyᴹ (Γᴹ ▷Iᴹ) i A} {xᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ) x}
  {yᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ) y} {Cᴹ : Tyᴹ Γᴹ i C} {Dᴹ : Tyᴹ Γᴹ i D} → Tmᴹ Γᴹ Cᴹ t →
  (e : _is_ {Γᴹ = Γᴹ} {A = Path A x y} {B = C} Cᴹ (PathTy {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ)) (rᴹ : Intᴹ Γᴹ r) (d : Dᴹ is Aᴹ [ oneI rᴹ ]ᶜ) → Tmᴹ Γᴹ Dᴹ (point t (fstω e) r (fstω d))
point-of {Γᴹ = Γᴹ} {A = A} {x = x} {y} {t} {r} {Aᴹ} {xᴹ} {yᴹ} tᴹ e rᴹ d = tm λ γ γᴹ →
  cast d γ γᴹ (point (t [ γ ] refl) (cong (_[ γ ]T) (fstω e)) (r [ γ ]I) refl)
    (carry (λ X e → (s : Tm ◇ (fst X [ γ ]T)) → of (snd X) γ γᴹ s → ∀ r (rᴹ : End r) → of Aᴹ (γ ,I r) (γᴹ , rᴹ)
        (point {A = A [ γ ↑I ]T} {x [ γ ] refl} {y [ γ ] refl} s (cong (_[ γ ]T) (sym (fstω e))) r refl))
      (λ s (sᴹ : Pathᶜ {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ γ γᴹ s) → points sᴹ) (symω e) (t [ γ ] refl) (value tᴹ γ γᴹ) (r [ γ ]I) (end rᴹ γ γᴹ))

-- A computable term, seen through its values
Values : (Γᴹ : Conᴹ Γ) {A : Ty Γ i} → Tyᴹ Γᴹ i A → Tm Γ A → Setω
Values Γᴹ Aᴹ t = ∀ γ (γᴹ : on Γᴹ γ) → of Aᴹ γ γᴹ (t [ γ ] refl)

by-values : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} {Aᴹ : Tyᴹ Γᴹ i A} {t : Tm Γ A} {f g : Values Γᴹ Aᴹ t} → f ≡ω g →
  _≡ω_ {A = Tmᴹ Γᴹ Aᴹ t} (tm f) (tm g)
by-values refl = refl

-- Paths are computable in the same way if their points are.
Points : {Γᴹ : Conᴹ Γ} {A : Ty (Γ ▷I) i} (Aᴹ : Tyᴹ (Γᴹ ▷Iᴹ) i A) {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)} →
  Tm Γ (Path A x y) → Setω
Points {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} t = ∀ γ (γᴹ : on Γᴹ γ) r (rᴹ : End r) →
  of Aᴹ (γ ,I r) (γᴹ , rᴹ) (point {A = A [ γ ↑I ]T} {x [ γ ] refl} {y [ γ ] refl} (t [ γ ] refl) refl r refl)

module _ {Γᴹ : Conᴹ Γ} {A : Ty (Γ ▷I) i} {Aᴹ : Tyᴹ (Γᴹ ▷Iᴹ) i A} {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)}
  {xᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ) x} {yᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ) y} where

  rebuilt : {t : Tm Γ (Path A x y)} {f g : Points {Γᴹ = Γᴹ} Aᴹ t} → f ≡ω g →
    {a : ∀ γ γᴹ → f γ γᴹ start at-start ≡ value xᴹ γ γᴹ} {b : ∀ γ γᴹ → f γ γᴹ finish at-finish ≡ value yᴹ γ γᴹ}
    {c : ∀ γ γᴹ → g γ γᴹ start at-start ≡ value xᴹ γ γᴹ} {d : ∀ γ γᴹ → g γ γᴹ finish at-finish ≡ value yᴹ γ γᴹ} →
    _≡ω_ {A = Tmᴹ Γᴹ (PathTy {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ) t} (tm λ γ γᴹ → line (f γ γᴹ) (a γ γᴹ) (b γ γᴹ)) (tm λ γ γᴹ → line (g γ γᴹ) (c γ γᴹ) (d γ γᴹ))
  rebuilt refl = refl

  same-points : {s t : Tm Γ (Path A x y)} (sᴹ : Tmᴹ Γᴹ (PathTy {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ) s) (tᴹ : Tmᴹ Γᴹ (PathTy {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ) t) (e : s ≡ t) →
    _≡ω_ {A = Points {Γᴹ = Γᴹ} Aᴹ t}
      (λ γ γᴹ r rᴹ → carry (λ v _ → of Aᴹ (γ ,I r) (γᴹ , rᴹ) (term v)) (points (value sᴹ γ γᴹ) r rᴹ)
        (closed-equal (cong (λ t → point {A = A [ γ ↑I ]T} {x [ γ ] refl} {y [ γ ] refl} (t [ γ ] refl) refl r refl) e)))
      (λ γ γᴹ → points (value tᴹ γ γᴹ)) →
    _≡ω_ {A = Σω (Tm Γ (Path A x y)) (Tmᴹ Γᴹ (PathTy {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ))} (s , sᴹ) (t , tᴹ)
  same-points {s = s} sᴹ tᴹ refl h = with-term (rebuilt h {λ γ γᴹ → from (value sᴹ γ γᴹ)} {λ γ γᴹ → to (value sᴹ γ γᴹ)}
      {λ γ γᴹ → from (value tᴹ γ γᴹ)} {λ γ γᴹ → to (value tᴹ γ γᴹ)})
    where
    with-term : {u v : Tmᴹ Γᴹ (PathTy {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ) s} → u ≡ω v → _≡ω_ {A = Σω (Tm Γ (Path A x y)) (Tmᴹ Γᴹ (PathTy {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ))} (s , u) (s , v)
    with-term refl = refl

  -- The path through all points of a path is that path.
  through-points : {t : Tm Γ (Path A x y)} {tᴹ : Tmᴹ Γᴹ (PathTy {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ) t}
    {uᴹ : Tmᴹ (Γᴹ ▷Iᴹ) Aᴹ (point (t [ pI ] refl) refl qI refl)}
    {a : _≡ω_ {A = Σω (Tm Γ _) (Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ))} (_ , uᴹ [ oneI startᴹ ]ᴹ refl) (x , xᴹ)}
    {b : _≡ω_ {A = Σω (Tm Γ _) (Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ))} (_ , uᴹ [ oneI finishᴹ ]ᴹ refl) (y , yᴹ)} →
    (∀ γ (γᴹ : on Γᴹ γ) r (rᴹ : End r) → value uᴹ (γ ,I r) (γᴹ , rᴹ) ≡ points (value tᴹ γ γᴹ) r rᴹ) →
    _≡ω_ {A = Σω (Tm Γ (Path A x y)) (Tmᴹ Γᴹ (PathTy {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ))}
      (_ , along-of {Aᴹ = Aᴹ} {xᴹ = xᴹ} {yᴹ} uᴹ a b refl) (t , tᴹ)
  through-points {tᴹ = tᴹ} {uᴹ} {a} {b} h = same-points (along-of {Aᴹ = Aᴹ} {xᴹ = xᴹ} {yᴹ} uᴹ a b refl) tᴹ Pathη
    (pointwise λ γ γᴹ → pointwise₀ λ r → pointwise₀ λ rᴹ →
      trans (points-along {Aᴹ = Aᴹ} {xᴹ = xᴹ} {yᴹ} uᴹ a b γ γᴹ r rᴹ) (h γ γᴹ r rᴹ))

  starts : {C D : Ty Γ i} {t : Tm Γ C} {Cᴹ : Tyᴹ Γᴹ i C} {Dᴹ : Tyᴹ Γᴹ i D} (tᴹ : Tmᴹ Γᴹ Cᴹ t) (e : _is_ {Γᴹ = Γᴹ} {A = Path A x y} {B = C} Cᴹ (PathTy {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ))
    (d : Dᴹ is Aᴹ [ oneI startᴹ ]Tᴹ) (d' : Dᴹ is Aᴹ [ oneI startᴹ ]Tᴹ [ idᴹ ]Tᴹ) →
    point-of {Aᴹ = Aᴹ} {xᴹ} {yᴹ} tᴹ e startᴹ d ≡ω xᴹ [ idᴹ ]ᴹ d'
  starts tᴹ refl refl d' = by-values {Aᴹ = Aᴹ [ oneI startᴹ ]Tᴹ} (pointwise λ γ γᴹ → from (value tᴹ γ γᴹ))

  finishes : {C D : Ty Γ i} {t : Tm Γ C} {Cᴹ : Tyᴹ Γᴹ i C} {Dᴹ : Tyᴹ Γᴹ i D} (tᴹ : Tmᴹ Γᴹ Cᴹ t) (e : _is_ {Γᴹ = Γᴹ} {A = Path A x y} {B = C} Cᴹ (PathTy {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ))
    (d : Dᴹ is Aᴹ [ oneI finishᴹ ]Tᴹ) (d' : Dᴹ is Aᴹ [ oneI finishᴹ ]Tᴹ [ idᴹ ]Tᴹ) →
    point-of {Aᴹ = Aᴹ} {xᴹ} {yᴹ} tᴹ e finishᴹ d ≡ω yᴹ [ idᴹ ]ᴹ d'
  finishes tᴹ refl refl d' = by-values {Aᴹ = Aᴹ [ oneI finishᴹ ]Tᴹ} (pointwise λ γ γᴹ → to (value tᴹ γ γᴹ))
