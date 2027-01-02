import Cubes.Decisions

module Cubes.Joining (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Cubes.Base Variables
open import Cubes.Decisions Variables
open Decisions decisions
open import Cubes.Impossible Variables
open import Cubes.Regions Variables
open import Cubes.Parts Variables
open import Cubes.Kan Variables

reached? : ∀ {Φ} {r : Int (cube Φ)} → Reached? r → Bool
reached? (is-reached _) = true
reached? (not-reached _) = false

when-reached : ∀ {Φ} {r : Int (cube Φ)} (d : Reached? r) → reached? d ≡ true → r ≡ finish
when-reached (is-reached f) e = f

then-reached : ∀ {Φ} {r : Int (cube Φ)} (d : Reached? r) → r ≡ finish → reached? d ≡ true
then-reached (is-reached _) f = refl
then-reached (not-reached n) f = no-proof (n f)

face-region : ∀ {Ψ} → Int (cube Ψ) → Region Ψ
face-region r = region (λ Φ ρ → reached? (decide Φ (r [ ρ ]I))) λ Φ ρ f Φ' δ → then-reached (decide Φ' (r [ ρ ∘ δ ]I)) (cong (_[ δ ]I) (when-reached (decide Φ (r [ ρ ]I)) f))

-- Sides for a given base
record SidesOf {Ψ : Cube} {A : Ty (cube Ψ) i} (L : Local Ψ i A) (a : Tm (cube Ψ) A) (g : Good L a) : Set (lev i) where
  constructor sides-of
  field
    {reached-at} : Int (cube Ψ)
    {along-at} : Int (cube Ψ ▷I)
    stays-at : along-at ≡ reached-at [ pI ]I
    {term-at} : Tm (cube Ψ ▷I ▷F along-at) (A [ pI ∘ pF ]T)
    sides-at-face : Sides L along-at term-at
    agrees-at : a [ pF {r = reached-at} ] refl ≡ term-at [ sides-start stays-at ] refl
    meets-at : Meets L {reached-at} stays-at sides-at-face g agrees-at
open SidesOf public

module _ {Ψ : Cube} {A : Ty (cube Ψ) i} {L : Local Ψ i A} where
  with-base : {a : Tm (cube Ψ) A} {g : Good L a} → SidesOf L a g → Open L
  with-base {a} {g} O = open-box {reached = reached-at O} {along-at O} (stays-at O) {term-at O} {a} (sides-at-face O) g (agrees-at O) (meets-at O)

  its-sides : (O : Open L) → SidesOf L (base-term O) (base O)
  its-sides O = sides-of {reached-at = reached O} {along-sides O} (face-stays O) {sides-term O} (all-sides O) (start-agrees O) (start-meets O)

module _ {Ψ : Cube} {A : Ty (cube Ψ) i} {L : Local Ψ i A} where
  infixl 40 _∣ˢ_
  _∣ˢ_ : {a : Tm (cube Ψ) A} {g : Good L a} → SidesOf L a g → ∀ {Φ} (ρ : Φ ⇒ Ψ) → SidesOf (L ∥ ρ) (a [ ρ ] refl) (g ∣ᵍ ρ)
  O ∣ˢ ρ = its-sides (with-base O ∣ᵒ ρ)

  composition-reached : (O : Open L) (f : reached O ≡ finish) → composed {L = L} O ≡ sides-term O [ sides-finish (face-stays O) f ] refl
  composition-reached O f = comp-reached {A = A} {reached O} {along-sides O} {face-stays O} {sides-term O} {base-term O} {start-agrees O} {e = refl} f

  last-side : (O : Open L) (f : reached O ≡ finish) → holds L Ψ id (sides-term O [ sides-finish (face-stays O) f ] refl)
  last-side O f = side (all-sides O) Ψ (id ,I finish) (trans (cong (_[ id ,I finish ]I) (face-stays O)) f)

module _ {Ψ : Cube} {A : Ty (cube Ψ) i} {L : Local Ψ i A} where
  -- Where the face of the sides is reached, a composition has the value of the sides.
  sides-part : (O : Open L) → Part L (composed O)
  known-on (sides-part O) = face-region (reached O)
  known (sides-part O) Φ ρ f = renamed L (sym (composition-reached (O ∣ᵒ ρ) (when-reached (decide Φ (reached O [ ρ ]I)) f))) (last-side (O ∣ᵒ ρ) (when-reached (decide Φ (reached O [ ρ ]I)) f))
  known-shift (sides-part O) Φ ρ f Φ' δ = trans (renamed-shift L (sym (composition-reached (O ∣ᵒ ρ) g)) (last-side (O ∣ᵒ ρ) g) Φ' δ)
      (cong (renamed L (sym (composition-reached (O ∣ᵒ (ρ ∘ δ)) (cong (_[ δ ]I) g)))) (side-shift (all-sides O) Φ (ρ ,I finish) _ Φ' δ))
    where
    g = when-reached (decide Φ (reached O [ ρ ]I)) f

-- The values of all compositions with a given base
module _ {Ψ : Cube} {A : Ty (cube Ψ) i} (L : Local Ψ i A) where
  record Joined Φ (ρ : Φ ⇒ Ψ) (t : Tm (cube Φ) (A [ ρ ]T)) (g : Good (L ∥ ρ) t) : Set (lev i) where
    constructor joined
    field
      join-of : ∀ Φ' (δ : Φ' ⇒ Φ) (O : SidesOf (L ∥ (ρ ∘ δ)) (t [ δ ] refl) (g ∣ᵍ δ)) → holds L Φ' (ρ ∘ δ) (composed (with-base O))
      join-of-shift : ∀ Φ' (δ : Φ' ⇒ Φ) O Φ'' (ε : Φ'' ⇒ Φ') → shift L Φ' (ρ ∘ δ) (composed (with-base O)) (join-of Φ' δ O) Φ'' ε ≡ join-of Φ'' (δ ∘ ε) (O ∣ˢ ε)
      join-of-reached : ∀ Φ' (δ : Φ' ⇒ Φ) O (f : reached-at O ≡ finish) → renamed L (composition-reached (with-base O) f) (join-of Φ' δ O) ≡ last-side (with-base O) f
  open Joined public

  joined-shift : ∀ Φ (ρ : Φ ⇒ Ψ) t g → Joined Φ ρ t g → ∀ Φ' (δ : Φ' ⇒ Φ) → Joined Φ' (ρ ∘ δ) (t [ δ ] refl) (g ∣ᵍ δ)
  joined-shift Φ ρ t g J Φ' δ = joined (λ Φ'' ε → join-of J Φ'' (δ ∘ ε)) (λ Φ'' ε → join-of-shift J Φ'' (δ ∘ ε)) (λ Φ'' ε → join-of-reached J Φ'' (δ ∘ ε))

  joined-equal : ∀ {Φ} {ρ : Φ ⇒ Ψ} {t g} (J J' : Joined Φ ρ t g) → (∀ Φ' δ O → join-of J Φ' δ O ≡ join-of J' Φ' δ O) → J ≡ J'
  joined-equal {Φ} {ρ} {t} {g} J J' h = build (pointwise λ Φ' → pointwise λ δ → pointwise λ O → h Φ' δ O)
    where
    build : ∀ {j j' a a' b b'} → j ≡ j' → _≡_ {A = Joined Φ ρ t g} (joined j a b) (joined j' a' b')
    build refl = refl

  module _ (C : Completion L) where
    private
      -- From where the face is reached and a second part
      module With Φ (ρ : Φ ⇒ Ψ) (O : Open (L ∥ ρ)) (P : Part (L ∥ ρ) (composed O))
        (agree : ∀ Φ' (δ : Φ' ⇒ Φ) f g → known P Φ' δ f ≡ known (sides-part O) Φ' δ g) where
        here-known : Part (L ∥ ρ) (composed O)
        here-known = both-parts P (sides-part O) agree

        both-reached : ∀ v (f : reached O ≡ finish) → renamed L (composition-reached O f) (completed C Φ ρ (composed O) here-known v) ≡ last-side O f
        both-reached v f = trans (cong (renamed L (composition-reached O f)) (trans (completed-reached C Φ ρ (composed O) here-known v (second-or {covers (known-on P) Φ id} g)) (known-second P (sides-part O) agree Φ id _ g)))
            (renamed-twice L (sym (composition-reached O f)) (composition-reached O f) (last-side O f))
          where
          g = then-reached (decide Φ (reached O)) f

    from-reached : ∀ {Φ} {ρ : Φ ⇒ Ψ} (O : Open (L ∥ ρ)) Φ' (δ : Φ' ⇒ Φ) (x : holds L Φ' (ρ ∘ δ) (composed (O ∣ᵒ δ))) →
      (∀ f → renamed L (composition-reached (O ∣ᵒ δ) f) x ≡ last-side (O ∣ᵒ δ) f) → ∀ g → x ≡ known (sides-part O) Φ' δ g
    from-reached O Φ' δ x h g = trans (sym (renamed-twice L (composition-reached (O ∣ᵒ δ) f) (sym (composition-reached (O ∣ᵒ δ) f)) x)) (cong (renamed L (sym (composition-reached (O ∣ᵒ δ) f))) (h f))
      where
      f = when-reached (decide Φ' (reached O [ δ ]I)) g

    -- Sides at a replacement, moved along another one
    onward-sides : ∀ {Φ} (ρ : Φ ⇒ Ψ) t (g : Good (L ∥ ρ) t) {Φ'} (δ : Φ' ⇒ Φ) → SidesOf (L ∥ (ρ ∘ δ)) (t [ δ ] refl) (g ∣ᵍ δ) → ∀ {Φ''} (ε : Φ'' ⇒ Φ') → SidesOf (L ∥ (ρ ∘ δ ∘ ε)) (t [ δ ∘ ε ] refl) (g ∣ᵍ (δ ∘ ε))
    onward-sides ρ t g δ O ε = O ∣ˢ ε

    -- If the compositions are known in a region of the base
    module _ (v : Variables) Φ (ρ : Φ ⇒ Ψ) t g (K : Region Φ) (m : ∀ Φ' (δ : Φ' ⇒ Φ) → covers K Φ' δ ≡ true → Joined Φ' (ρ ∘ δ) (t [ δ ] refl) (g ∣ᵍ δ))
      (b : ∀ Φ' (δ : Φ' ⇒ Φ) f Φ'' (ε : Φ'' ⇒ Φ') → joined-shift Φ' (ρ ∘ δ) (t [ δ ] refl) (g ∣ᵍ δ) (m Φ' δ f) Φ'' ε ≡ m Φ'' (δ ∘ ε) (covers-stays K Φ' δ f Φ'' ε)) where
      private
        same-join-of : ∀ {Φ} {ρ : Φ ⇒ Ψ} {t g} (J J' : Joined Φ ρ t g) → J ≡ J' → ∀ O → join-of J Φ id O ≡ join-of J' Φ id O
        same-join-of J .J refl O = refl

        from-base : ∀ Φ' (δ : Φ' ⇒ Φ) (O : SidesOf (L ∥ (ρ ∘ δ)) (t [ δ ] refl) (g ∣ᵍ δ)) → Part (L ∥ (ρ ∘ δ)) (composed (with-base O))
        known-on (from-base Φ' δ O) = K ∣ʳ δ
        known (from-base Φ' δ O) Φ'' ε f = join-of (m Φ'' (δ ∘ ε) f) Φ'' id (onward-sides ρ t g δ O ε)
        known-shift (from-base Φ' δ O) Φ'' ε f Φ''' ε' = trans (join-of-shift (m Φ'' (δ ∘ ε) f) Φ'' id (onward-sides ρ t g δ O ε) Φ''' ε') (same-join-of (joined-shift Φ'' (ρ ∘ δ ∘ ε) (t [ δ ∘ ε ] refl) (g ∣ᵍ (δ ∘ ε)) (m Φ'' (δ ∘ ε) f) Φ''' ε') (m Φ''' (δ ∘ ε ∘ ε') (covers-stays K Φ'' (δ ∘ ε) f Φ''' ε')) (b Φ'' (δ ∘ ε) f Φ''' ε') (onward-sides ρ t g δ O (ε ∘ ε')))

        base-agrees : ∀ Φ' (δ : Φ' ⇒ Φ) O Φ'' (ε : Φ'' ⇒ Φ') f g → known (from-base Φ' δ O) Φ'' ε f ≡ known (sides-part (with-base O)) Φ'' ε g
        base-agrees Φ' δ O Φ'' ε f = from-reached (with-base O) Φ'' ε (known (from-base Φ' δ O) Φ'' ε f) (join-of-reached (m Φ'' (δ ∘ ε) f) Φ'' id (onward-sides ρ t g δ O ε))

      joined-from : Joined Φ ρ t g
      join-of joined-from Φ' δ O = completed C Φ' (ρ ∘ δ) (composed (with-base O)) (With.here-known Φ' (ρ ∘ δ) (with-base O) (from-base Φ' δ O) (base-agrees Φ' δ O)) (λ _ → v)
      join-of-shift joined-from Φ' δ O Φ'' ε = completed-shift C Φ' (ρ ∘ δ) (composed (with-base O)) (With.here-known Φ' (ρ ∘ δ) (with-base O) (from-base Φ' δ O) (base-agrees Φ' δ O)) (λ _ → v) Φ'' ε (λ _ → v)
      join-of-reached joined-from Φ' δ O = With.both-reached Φ' (ρ ∘ δ) (with-base O) (from-base Φ' δ O) (base-agrees Φ' δ O) (λ _ → v)

      joined-from-there : (f : covers K Φ id ≡ true) → joined-from ≡ m Φ id f
      joined-from-there f = joined-equal joined-from (m Φ id f) λ Φ' δ O →
        trans (completed-reached C Φ' (ρ ∘ δ) (composed (with-base O)) (With.here-known Φ' (ρ ∘ δ) (with-base O) (from-base Φ' δ O) (base-agrees Φ' δ O)) (λ _ → v) (first-or (covers-stays K Φ id f Φ' δ)))
          (trans (known-first (from-base Φ' δ O) (sides-part (with-base O)) (base-agrees Φ' δ O) Φ' id _ (covers-stays K Φ id f Φ' δ)) (same-join-of (m Φ' δ (covers-stays K Φ id f Φ' δ)) (joined-shift Φ ρ t g (m Φ id f) Φ' δ) (sym (b Φ id f Φ' δ)) O))

    -- If the compositions with this base are known for some of the sides
    record For Φ (ρ : Φ ⇒ Ψ) t (g : Good (L ∥ ρ) t) : Set (lev i) where
      field
        good-sides : ∀ Φ' (δ : Φ' ⇒ Φ) → SidesOf (L ∥ (ρ ∘ δ)) (t [ δ ] refl) (g ∣ᵍ δ) → Bool
        good-stays : ∀ Φ' (δ : Φ' ⇒ Φ) O → good-sides Φ' δ O ≡ true → ∀ Φ'' (ε : Φ'' ⇒ Φ') → good-sides Φ'' (δ ∘ ε) (O ∣ˢ ε) ≡ true
        not-good : ∀ Φ' (δ : Φ' ⇒ Φ) O → (good-sides Φ' δ O ≡ true → ⊥ᵖ) → Variables
        join-good : ∀ Φ' (δ : Φ' ⇒ Φ) O → good-sides Φ' δ O ≡ true → holds L Φ' (ρ ∘ δ) (composed (with-base O))
        join-good-shift : ∀ Φ' (δ : Φ' ⇒ Φ) O h Φ'' (ε : Φ'' ⇒ Φ') → shift L Φ' (ρ ∘ δ) (composed (with-base O)) (join-good Φ' δ O h) Φ'' ε ≡ join-good Φ'' (δ ∘ ε) (O ∣ˢ ε) (good-stays Φ' δ O h Φ'' ε)
        join-good-reached : ∀ Φ' (δ : Φ' ⇒ Φ) O h (f : reached-at O ≡ finish) → renamed L (composition-reached (with-base O) f) (join-good Φ' δ O h) ≡ last-side (with-base O) f

    module _ {Φ} {ρ : Φ ⇒ Ψ} {t} {g : Good (L ∥ ρ) t} (F : For Φ ρ t g) where
      open For F
      private
        from-good : ∀ Φ' (δ : Φ' ⇒ Φ) (O : SidesOf (L ∥ (ρ ∘ δ)) (t [ δ ] refl) (g ∣ᵍ δ)) → Part (L ∥ (ρ ∘ δ)) (composed (with-base O))
        known-on (from-good Φ' δ O) = region (λ Φ'' ε → good-sides Φ'' (δ ∘ ε) (onward-sides ρ t g δ O ε)) (λ Φ'' ε f Φ''' ε' → good-stays Φ'' (δ ∘ ε) (onward-sides ρ t g δ O ε) f Φ''' ε')
        known (from-good Φ' δ O) Φ'' ε f = join-good Φ'' (δ ∘ ε) (onward-sides ρ t g δ O ε) f
        known-shift (from-good Φ' δ O) Φ'' ε f Φ''' ε' = join-good-shift Φ'' (δ ∘ ε) (onward-sides ρ t g δ O ε) f Φ''' ε'

        good-agrees : ∀ Φ' (δ : Φ' ⇒ Φ) O Φ'' (ε : Φ'' ⇒ Φ') f g → known (from-good Φ' δ O) Φ'' ε f ≡ known (sides-part (with-base O)) Φ'' ε g
        good-agrees Φ' δ O Φ'' ε f = from-reached (with-base O) Φ'' ε (known (from-good Φ' δ O) Φ'' ε f) (join-good-reached Φ'' (δ ∘ ε) (onward-sides ρ t g δ O ε) f)

        is-needed : ∀ Φ' (δ : Φ' ⇒ Φ) O → (good-sides Φ' δ O or reached? (decide Φ' (reached-at O)) ≡ true → ⊥ᵖ) → Variables
        is-needed Φ' δ O no = not-good Φ' δ O λ e → no (first-or e)

      joined-for : Joined Φ ρ t g
      join-of joined-for Φ' δ O = completed C Φ' (ρ ∘ δ) (composed (with-base O)) (With.here-known Φ' (ρ ∘ δ) (with-base O) (from-good Φ' δ O) (good-agrees Φ' δ O)) (is-needed Φ' δ O)
      join-of-shift joined-for Φ' δ O Φ'' ε = completed-shift C Φ' (ρ ∘ δ) (composed (with-base O)) (With.here-known Φ' (ρ ∘ δ) (with-base O) (from-good Φ' δ O) (good-agrees Φ' δ O)) (is-needed Φ' δ O) Φ'' ε (is-needed Φ'' (δ ∘ ε) (onward-sides ρ t g δ O ε))
      join-of-reached joined-for Φ' δ O = With.both-reached Φ' (ρ ∘ δ) (with-base O) (from-good Φ' δ O) (good-agrees Φ' δ O) (is-needed Φ' δ O)

      joined-for-good : ∀ Φ' (δ : Φ' ⇒ Φ) O (h : good-sides Φ' δ O ≡ true) → join-of joined-for Φ' δ O ≡ join-good Φ' δ O h
      joined-for-good Φ' δ O h = trans (completed-reached C Φ' (ρ ∘ δ) (composed (with-base O)) (With.here-known Φ' (ρ ∘ δ) (with-base O) (from-good Φ' δ O) (good-agrees Φ' δ O)) (is-needed Φ' δ O) (first-or h))
        (known-first (from-good Φ' δ O) (sides-part (with-base O)) (good-agrees Φ' δ O) Φ' id _ h)

-- The values of compositions depend only on what is said over their own cube.
module _ {Ψ : Cube} {A : Ty (cube Ψ) i} {L : Local Ψ i A} {Φ : Cube} {ρ : Φ ⇒ Ψ} {t : Tm (cube Φ) (A [ ρ ]T)} {g : Good (L ∥ ρ) t} where
  over-own : Joined L Φ ρ t g → Joined (L ∥ ρ) Φ id t g
  over-own J = joined (join-of J) (join-of-shift J) (join-of-reached J)

  from-own : Joined (L ∥ ρ) Φ id t g → Joined L Φ ρ t g
  from-own J = joined (join-of J) (join-of-shift J) (join-of-reached J)
