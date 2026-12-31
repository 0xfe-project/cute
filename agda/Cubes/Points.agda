module Cubes.Points where

open import Equality
open import Syntax.Contexts
open import Syntax.Paths
open import Model.Sorts using (Σω; fst; snd; _,_; fstω)
open import Cubes.Base
open import Cubes.Contexts
open Contexts contexts
open import Model.Lifting sorts substitutions contexts

-- The points of a path over a cube and over everything the cube is replaced by, with the given ends.
-- What a point is does not matter here, only how points are shifted.
record Line {ℓ} {Ψ : Cube} (P : ∀ Φ (ρ : Φ ⇒ Ψ) → Int (cube Φ) → Set ℓ)
  (S : ∀ Φ (ρ : Φ ⇒ Ψ) r → P Φ ρ r → ∀ Φ' (ρ' : Φ' ⇒ Φ) → P Φ' (ρ ∘ ρ') (r [ ρ' ]I))
  (xᴹ : ∀ Φ (ρ : Φ ⇒ Ψ) → P Φ ρ start) (yᴹ : ∀ Φ (ρ : Φ ⇒ Ψ) → P Φ ρ finish) : Set ℓ where
  constructor line
  field
    points : ∀ Φ (ρ : Φ ⇒ Ψ) r → P Φ ρ r
    points-shift : ∀ Φ (ρ : Φ ⇒ Ψ) r Φ' (ρ' : Φ' ⇒ Φ) → S Φ ρ r (points Φ ρ r) Φ' ρ' ≡ points Φ' (ρ ∘ ρ') (r [ ρ' ]I)
    from : ∀ Φ (ρ : Φ ⇒ Ψ) → points Φ ρ start ≡ xᴹ Φ ρ
    to : ∀ Φ (ρ : Φ ⇒ Ψ) → points Φ ρ finish ≡ yᴹ Φ ρ
open Line public

module _ {ℓ} {Ψ : Cube} {P : ∀ Φ (ρ : Φ ⇒ Ψ) → Int (cube Φ) → Set ℓ}
  {S : ∀ Φ (ρ : Φ ⇒ Ψ) r → P Φ ρ r → ∀ Φ' (ρ' : Φ' ⇒ Φ) → P Φ' (ρ ∘ ρ') (r [ ρ' ]I)}
  {xᴹ : ∀ Φ (ρ : Φ ⇒ Ψ) → P Φ ρ start} {yᴹ : ∀ Φ (ρ : Φ ⇒ Ψ) → P Φ ρ finish} where

  line-equal : (L M : Line P S xᴹ yᴹ) → (∀ Φ ρ r → points L Φ ρ r ≡ points M Φ ρ r) → L ≡ M
  line-equal L M e = build (pointwise λ Φ → pointwise λ ρ → pointwise λ r → e Φ ρ r) (points-shift L) (points-shift M) (from L) (from M) (to L) (to M)
    where
    build : {f g : ∀ Φ (ρ : Φ ⇒ Ψ) r → P Φ ρ r} → f ≡ g → ∀ a b c d h k → _≡_ {A = Line P S xᴹ yᴹ} (line f a c h) (line g b d k)
    build refl a b c d h k = refl

  line-shift : Line P S xᴹ yᴹ → ∀ Φ (ρ : Φ ⇒ Ψ) →
    Line (λ Φ' ρ' → P Φ' (ρ ∘ ρ')) (λ Φ' ρ' → S Φ' (ρ ∘ ρ')) (λ Φ' ρ' → xᴹ Φ' (ρ ∘ ρ')) (λ Φ' ρ' → yᴹ Φ' (ρ ∘ ρ'))
  points (line-shift L Φ ρ) Φ' ρ' = points L Φ' (ρ ∘ ρ')
  points-shift (line-shift L Φ ρ) Φ' ρ' = points-shift L Φ' (ρ ∘ ρ')
  from (line-shift L Φ ρ) Φ' ρ' = from L Φ' (ρ ∘ ρ')
  to (line-shift L Φ ρ) Φ' ρ' = to L Φ' (ρ ∘ ρ')

wholeI : {Γᴹ : Conᴹ Γ} {Ψ : Cube} {γ : Sub (cube Ψ) Γ} → Elem Γᴹ Ψ γ → (r : Int (cube Ψ)) → Elem (Γᴹ ▷Iᴹ) Ψ (γ ,I r)
at (wholeI x r) Φ ρ = x ∣ ρ
at-move (wholeI x r) _ _ _ _ = refl

-- A point of a path after its context is replaced
spot : {A : Ty (Γ ▷I) i} {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)} (γ : Sub Δ Γ) → Tm Δ (Path A x y [ γ ]T) → (r : Int Δ) → Tm Δ (A [ γ ,I r ]T)
spot {A = A} {x} {y} γ s r = point {A = A [ γ ↑I ]T} {x [ γ ] refl} {y [ γ ] refl} s refl r refl

module _ {Γᴹ : Conᴹ Γ} {A : Ty (Γ ▷I) i} (Aᴹ : Tyᴹ (Γᴹ ▷Iᴹ) i A) {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)}
  (xᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ) x) (yᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ) y) where

  Lineᶜ : ∀ Ψ γ → Elem Γᴹ Ψ γ → Tm (cube Ψ) (Path A x y [ γ ]T) → Set (lev i)
  Lineᶜ Ψ γ z s = Line
    (λ Φ ρ r → of Aᴹ Φ (γ ∘ ρ ,I r) (wholeI (z ∣ ρ) r) (spot {A = A} {x} {y} (γ ∘ ρ) (s [ ρ ] refl) r))
    (λ Φ ρ r → of-shift Aᴹ Φ (γ ∘ ρ ,I r) (wholeI (z ∣ ρ) r) (spot {A = A} {x} {y} (γ ∘ ρ) (s [ ρ ] refl) r))
    (λ Φ ρ → value xᴹ Φ (γ ∘ ρ) (z ∣ ρ)) (λ Φ ρ → value yᴹ Φ (γ ∘ ρ) (z ∣ ρ))

  Pathᶜ : Tyᴹ Γᴹ i (Path A x y)
  of Pathᶜ = Lineᶜ
  of-shift Pathᶜ Ψ γ z s L = line-shift L
  of-id Pathᶜ _ _ _ _ _ = refl
  of-∘ Pathᶜ _ _ _ _ _ _ _ _ _ = refl

module _ {Γᴹ : Conᴹ Γ} {A : Ty (Γ ▷I) i} {Aᴹ : Tyᴹ (Γᴹ ▷Iᴹ) i A} {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)}
  {xᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ) x} {yᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ) y} where

  opaque
    along-of : {t : Tm (Γ ▷I) A} (tᴹ : Tmᴹ (Γᴹ ▷Iᴹ) Aᴹ t) {C : Ty Γ i} {Cᴹ : Tyᴹ Γᴹ i C}
      (a : _≡ω_ {A = Σω (Tm Γ (A [ ⟨ start ⟩I ]T)) (Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ))} (_ , tᴹ [ oneI startᴹ ]ᴹ refl) (x , xᴹ))
      (b : _≡ω_ {A = Σω (Tm Γ (A [ ⟨ finish ⟩I ]T)) (Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ))} (_ , tᴹ [ oneI finishᴹ ]ᴹ refl) (y , yᴹ))
      (e : _is_ {Γᴹ = Γᴹ} {A = Path A x y} {B = C} Cᴹ (Pathᶜ {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ)) → Tmᴹ Γᴹ Cᴹ (along t (fstω a) (fstω b) (fstω e))
    along-of {t} tᴹ {Cᴹ = Cᴹ} a b e = retype {t = along t (fstω a) (fstω b) refl} {Aᴹ = Pathᶜ {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ} {Bᴹ = Cᴹ} e (with-ends a b)
      where
      with-ends : {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)}
        {xᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ) x} {yᴹ : Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ) y}
        (a : _≡ω_ {A = Σω (Tm Γ (A [ ⟨ start ⟩I ]T)) (Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ))} (_ , tᴹ [ oneI startᴹ ]ᴹ refl) (x , xᴹ))
        (b : _≡ω_ {A = Σω (Tm Γ (A [ ⟨ finish ⟩I ]T)) (Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ))} (_ , tᴹ [ oneI finishᴹ ]ᴹ refl) (y , yᴹ)) →
        Tmᴹ Γᴹ (Pathᶜ {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ) (along t (fstω a) (fstω b) refl)
      points (value (with-ends a b) Ψ γ z) Φ ρ r = value tᴹ Φ (γ ∘ ρ ,I r) (wholeI (z ∣ ρ) r)
      points-shift (value (with-ends a b) Ψ γ z) Φ ρ r = value-shift tᴹ Φ (γ ∘ ρ ,I r) (wholeI (z ∣ ρ) r)
      from (value (with-ends refl b) Ψ γ z) _ _ = refl
      to (value (with-ends a refl) Ψ γ z) _ _ = refl
      value-shift (with-ends a b) _ _ _ _ _ = refl

    points-along : {t : Tm (Γ ▷I) A} (tᴹ : Tmᴹ (Γᴹ ▷Iᴹ) Aᴹ t)
      (a : _≡ω_ {A = Σω (Tm Γ (A [ ⟨ start ⟩I ]T)) (Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ))} (_ , tᴹ [ oneI startᴹ ]ᴹ refl) (x , xᴹ))
      (b : _≡ω_ {A = Σω (Tm Γ (A [ ⟨ finish ⟩I ]T)) (Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ))} (_ , tᴹ [ oneI finishᴹ ]ᴹ refl) (y , yᴹ)) →
      ∀ Ψ γ (z : Elem Γᴹ Ψ γ) Φ (ρ : Φ ⇒ Ψ) r →
      points (value (along-of {t = t} tᴹ {Cᴹ = Pathᶜ {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ} a b refl) Ψ γ z) Φ ρ r ≡ value tᴹ Φ (γ ∘ ρ ,I r) (wholeI (z ∣ ρ) r)
    points-along {t} tᴹ a b Ψ γ z Φ ρ r = refl

  look : {C : Ty Γ i} {Cᴹ : Tyᴹ Γᴹ i C} (e : _is_ {Γᴹ = Γᴹ} {A = Path A x y} {B = C} Cᴹ (Pathᶜ {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ)) → ∀ Ψ γ (z : Elem Γᴹ Ψ γ) s → of Cᴹ Ψ γ z s → ∀ r →
    of Aᴹ Ψ (γ ,I r) (wholeI z r) (point {A = A [ γ ↑I ]T} {x [ γ ] refl} {y [ γ ] refl} s (cong (_[ γ ]T) (fstω e)) r refl)
  look e Ψ γ z s sᴹ r = carry (λ X e → (s : Tm (cube Ψ) (fst X [ γ ]T)) → of (snd X) Ψ γ z s →
      of Aᴹ Ψ (γ ,I r) (wholeI z r) (point {A = A [ γ ↑I ]T} {x [ γ ] refl} {y [ γ ] refl} s (cong (_[ γ ]T) (sym (fstω e))) r refl))
    (λ s (L : Lineᶜ Aᴹ xᴹ yᴹ Ψ γ z s) → points L Ψ id r) (symω e) s sᴹ

  look-shift : {C : Ty Γ i} {Cᴹ : Tyᴹ Γᴹ i C} (e : _is_ {Γᴹ = Γᴹ} {A = Path A x y} {B = C} Cᴹ (Pathᶜ {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ)) → ∀ Ψ γ (z : Elem Γᴹ Ψ γ) s (sᴹ : of Cᴹ Ψ γ z s) r Φ (ρ : Φ ⇒ Ψ) →
    of-shift Aᴹ Ψ (γ ,I r) (wholeI z r) (point {A = A [ γ ↑I ]T} {x [ γ ] refl} {y [ γ ] refl} s (cong (_[ γ ]T) (fstω e)) r refl) (look {Cᴹ = Cᴹ} e Ψ γ z s sᴹ r) Φ ρ
      ≡ look {Cᴹ = Cᴹ} e Φ (γ ∘ ρ) (z ∣ ρ) (s [ ρ ] refl) (of-shift Cᴹ Ψ γ z s sᴹ Φ ρ) (r [ ρ ]I)
  look-shift refl Ψ γ z s sᴹ r Φ ρ = points-shift sᴹ Ψ id r Φ ρ

  opaque
    point-of : {C D : Ty Γ i} {t : Tm Γ C} {Cᴹ : Tyᴹ Γᴹ i C} {Dᴹ : Tyᴹ Γᴹ i D} {r : Int Γ} → Tmᴹ Γᴹ Cᴹ t →
      (e : _is_ {Γᴹ = Γᴹ} {A = Path A x y} {B = C} Cᴹ (Pathᶜ {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ)) (rᴹ : Intᴹ Γᴹ r) (d : Dᴹ is Aᴹ [ oneI rᴹ ]Tᴹ) → Tmᴹ Γᴹ Dᴹ (point t (fstω e) r (fstω d))
    point-of {t = t} {Cᴹ} {Dᴹ} {r} tᴹ e rᴹ d = retype {t = point t (fstω e) r refl} {Aᴹ = Aᴹ [ oneI rᴹ ]Tᴹ} {Bᴹ = Dᴹ} d (tm
      (λ Ψ γ z → look {Cᴹ = Cᴹ} e Ψ γ z (t [ γ ] refl) (value tᴹ Ψ γ z) (r [ γ ]I))
      (λ Ψ γ z Φ ρ → trans (look-shift {Cᴹ = Cᴹ} e Ψ γ z (t [ γ ] refl) (value tᴹ Ψ γ z) (r [ γ ]I) Φ ρ)
        (cong (λ v → look {Cᴹ = Cᴹ} e Φ (γ ∘ ρ) (z ∣ ρ) (t [ γ ∘ ρ ] refl) v (r [ γ ∘ ρ ]I)) (value-shift tᴹ Ψ γ z Φ ρ))))

  -- The points of a path after places are replaced
  points-later : {t : Tm Γ (Path A x y)} (tᴹ : Tmᴹ Γᴹ (Pathᶜ {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ) t) → ∀ Ψ γ (z : Elem Γᴹ Ψ γ) Φ (ρ : Φ ⇒ Ψ) r →
    points (value tᴹ Ψ γ z) Φ ρ r ≡ points (value tᴹ Φ (γ ∘ ρ) (z ∣ ρ)) Φ id r
  points-later {t} tᴹ Ψ γ z Φ ρ r = same (value-shift tᴹ Ψ γ z Φ ρ)
    where
    same : {L : Lineᶜ Aᴹ xᴹ yᴹ Φ (γ ∘ ρ) (z ∣ ρ) (t [ γ ∘ ρ ] refl)} → line-shift (value tᴹ Ψ γ z) Φ ρ ≡ L → points (value tᴹ Ψ γ z) Φ ρ r ≡ points L Φ id r
    same refl = refl

  -- A path that is equal to the path through some points is computable in the same way if its points are.
  through-points : {u : Tm (Γ ▷I) A} (uᴹ : Tmᴹ (Γᴹ ▷Iᴹ) Aᴹ u)
    (a : _≡ω_ {A = Σω (Tm Γ (A [ ⟨ start ⟩I ]T)) (Tmᴹ Γᴹ (Aᴹ [ oneI startᴹ ]Tᴹ))} (_ , uᴹ [ oneI startᴹ ]ᴹ refl) (x , xᴹ))
    (b : _≡ω_ {A = Σω (Tm Γ (A [ ⟨ finish ⟩I ]T)) (Tmᴹ Γᴹ (Aᴹ [ oneI finishᴹ ]Tᴹ))} (_ , uᴹ [ oneI finishᴹ ]ᴹ refl) (y , yᴹ))
    {t : Tm Γ (Path A x y)} (tᴹ : Tmᴹ Γᴹ (Pathᶜ {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ) t) (e : along u (fstω a) (fstω b) refl ≡ t) →
    (∀ Φ γ (z : Elem Γᴹ Φ γ) r →
      carry₀ (λ v _ → of Aᴹ Φ (γ ,I r) (wholeI z r) v) (value uᴹ Φ (γ ,I r) (wholeI z r)) (cong (λ t → spot {A = A} {x} {y} γ (t [ γ ] refl) r) e)
        ≡ points (value tᴹ Φ γ z) Φ id r) →
    _≡ω_ {A = Σω (Tm Γ (Path A x y)) (Tmᴹ Γᴹ (Pathᶜ {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ))} (_ , along-of {t = u} uᴹ {Cᴹ = Pathᶜ {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ} a b refl) (t , tᴹ)
  through-points {u} uᴹ a b tᴹ refl h = with-term (tm-equal path tᴹ λ Ψ γ z → line-equal (value path Ψ γ z) (value tᴹ Ψ γ z) (same Ψ γ z))
    where
    path : Tmᴹ Γᴹ (Pathᶜ {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ) (along u (fstω a) (fstω b) refl)
    path = along-of {t = u} uᴹ {Cᴹ = Pathᶜ {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ} a b refl
    same : ∀ Ψ γ (z : Elem Γᴹ Ψ γ) Φ (ρ : Φ ⇒ Ψ) r → points (value path Ψ γ z) Φ ρ r ≡ points (value tᴹ Ψ γ z) Φ ρ r
    same Ψ γ z Φ ρ r = trans (points-along {t = u} uᴹ a b Ψ γ z Φ ρ r) (trans (h Φ (γ ∘ ρ) (z ∣ ρ) r) (sym (points-later tᴹ Ψ γ z Φ ρ r)))
    with-term : {s : Tm Γ (Path A x y)} {u v : Tmᴹ Γᴹ (Pathᶜ {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ) s} → u ≡ω v → _≡ω_ {A = Σω (Tm Γ (Path A x y)) (Tmᴹ Γᴹ (Pathᶜ {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ))} (s , u) (s , v)
    with-term refl = refl

  opaque
    unfolding point-of

    starts : {C D : Ty Γ i} {t : Tm Γ C} {Cᴹ : Tyᴹ Γᴹ i C} {Dᴹ : Tyᴹ Γᴹ i D} (tᴹ : Tmᴹ Γᴹ Cᴹ t) (e : _is_ {Γᴹ = Γᴹ} {A = Path A x y} {B = C} Cᴹ (Pathᶜ {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ))
      (d : Dᴹ is Aᴹ [ oneI startᴹ ]Tᴹ) (d' : Dᴹ is Aᴹ [ oneI startᴹ ]Tᴹ [ idᴹ ]Tᴹ) → point-of {Cᴹ = Cᴹ} {Dᴹ} tᴹ e startᴹ d ≡ω xᴹ [ idᴹ ]ᴹ d'
    starts tᴹ refl refl d' = tm-equal _ _ λ Ψ γ z → from (value tᴹ Ψ γ z) Ψ id

    finishes : {C D : Ty Γ i} {t : Tm Γ C} {Cᴹ : Tyᴹ Γᴹ i C} {Dᴹ : Tyᴹ Γᴹ i D} (tᴹ : Tmᴹ Γᴹ Cᴹ t) (e : _is_ {Γᴹ = Γᴹ} {A = Path A x y} {B = C} Cᴹ (Pathᶜ {Γᴹ = Γᴹ} {A} Aᴹ {x} {y} xᴹ yᴹ))
      (d : Dᴹ is Aᴹ [ oneI finishᴹ ]Tᴹ) (d' : Dᴹ is Aᴹ [ oneI finishᴹ ]Tᴹ [ idᴹ ]Tᴹ) → point-of {Cᴹ = Cᴹ} {Dᴹ} tᴹ e finishᴹ d ≡ω yᴹ [ idᴹ ]ᴹ d'
    finishes tᴹ refl refl d' = tm-equal _ _ λ Ψ γ z → to (value tᴹ Ψ γ z) Ψ id
