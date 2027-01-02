module Cubes.Partial (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Cubes.Base Variables
open import Cubes.Decisions Variables using (⊥ᵖ)
open import Cubes.Impossible Variables
open import Cubes.Regions Variables
open import Cubes.Kan Variables using (Part; known-on; known; known-shift)
open import Cubes.Parts Variables

-- What is said about an element of a type is either one of the given values, or, if there are variables, that nothing is known yet,
-- except in a region where it has a value.
data Partly {Ψ : Cube} {A : Ty (cube Ψ) i} (H : Local Ψ i A) (t : Tm (cube Ψ) A) : Set (lev i)
partly-shift : {Ψ : Cube} {A : Ty (cube Ψ) i} {H : Local Ψ i A} {t : Tm (cube Ψ) A} → Partly H t → ∀ Φ (ρ : Φ ⇒ Ψ) → Partly (H ∥ ρ) (t [ ρ ] refl)

Values-on : {Ψ : Cube} {A : Ty (cube Ψ) i} (H : Local Ψ i A) → Tm (cube Ψ) A → Region Ψ → Set (lev i)
Values-on {Ψ = Ψ} H t K = ∀ Φ (ρ : Φ ⇒ Ψ) → covers K Φ ρ ≡ true → Partly (H ∥ ρ) (t [ ρ ] refl)

Natural-on : {Ψ : Cube} {A : Ty (cube Ψ) i} (H : Local Ψ i A) (t : Tm (cube Ψ) A) (K : Region Ψ) → Values-on H t K → Prop
Natural-on {Ψ = Ψ} H t K values = ∀ Φ (ρ : Φ ⇒ Ψ) f Φ' (δ : Φ' ⇒ Φ) → partly-shift (values Φ ρ f) Φ' δ ≡ values Φ' (ρ ∘ δ) (covers-stays K Φ ρ f Φ' δ)

data Partly {Ψ = Ψ} H t where
  known-value : holds H Ψ id t → Partly H t
  unknown-value : Variables → (K : Region Ψ) → (covers K Ψ id ≡ true → ⊥ᵖ) → (values : ∀ Φ (ρ : Φ ⇒ Ψ) → covers K Φ ρ ≡ true → Partly (H ∥ ρ) (t [ ρ ] refl)) →
    (∀ Φ (ρ : Φ ⇒ Ψ) f Φ' (δ : Φ' ⇒ Φ) → partly-shift (values Φ ρ f) Φ' δ ≡ values Φ' (ρ ∘ δ) (covers-stays K Φ ρ f Φ' δ)) → Partly H t

-- The value in the region, or that nothing is known
in-region-or : {Ψ : Cube} {A : Ty (cube Ψ) i} (H : Local Ψ i A) (t : Tm (cube Ψ) A) (K : Region Ψ) (v : (covers K Ψ id ≡ true → ⊥ᵖ) → Variables) (values : Values-on H t K) → Natural-on H t K values → Whether (covers K Ψ id) → Partly H t

partly-shift {Ψ = Ψ} {H = H} {t} (known-value h) Φ ρ = known-value (shift H Ψ id t h Φ ρ)
partly-shift {H = H} {t} (unknown-value v K no values natural) Φ ρ =
  in-region-or (H ∥ ρ) (t [ ρ ] refl) (K ∣ʳ ρ) (λ _ → v) (λ Φ' δ → values Φ' (ρ ∘ δ)) (λ Φ' δ → natural Φ' (ρ ∘ δ)) (whether (covers K Φ ρ))

in-region-or {Ψ = Ψ} H t K v values natural (it-is f) = values Ψ id f
in-region-or H t K v values natural (it-is-not no) = unknown-value (v no) K no values natural

module _ {Ψ : Cube} {A : Ty (cube Ψ) i} (H : Local Ψ i A) where
  in-region-shift : ∀ t (K : Region Ψ) v (values : Values-on H t K) natural (d : Whether (covers K Ψ id)) Φ (ρ : Φ ⇒ Ψ) v' (d' : Whether (covers K Φ ρ)) →
    partly-shift (in-region-or H t K v values natural d) Φ ρ ≡ in-region-or (H ∥ ρ) (t [ ρ ] refl) (K ∣ʳ ρ) v' (λ Φ' δ → values Φ' (ρ ∘ δ)) (λ Φ' δ → natural Φ' (ρ ∘ δ)) d'
  in-region-shift t K v values natural (it-is f) Φ ρ v' (it-is f') = natural Ψ id f Φ ρ
  in-region-shift t K v values natural (it-is f) Φ ρ v' (it-is-not no) = nothing-equal (no (covers-stays K Ψ id f Φ ρ))
  in-region-shift t K v values natural (it-is-not no) Φ ρ v' d' = any-decision (whether (covers K Φ ρ)) d'
    where
    any-decision : (d d' : Whether (covers K Φ ρ)) → in-region-or (H ∥ ρ) (t [ ρ ] refl) (K ∣ʳ ρ) (λ _ → v no) (λ Φ' δ → values Φ' (ρ ∘ δ)) (λ Φ' δ → natural Φ' (ρ ∘ δ)) d ≡
      in-region-or (H ∥ ρ) (t [ ρ ] refl) (K ∣ʳ ρ) v' (λ Φ' δ → values Φ' (ρ ∘ δ)) (λ Φ' δ → natural Φ' (ρ ∘ δ)) d'
    any-decision (it-is f) (it-is f') = refl
    any-decision (it-is f) (it-is-not no) = nothing-equal (no f)
    any-decision (it-is-not no) (it-is f) = nothing-equal (no f)
    any-decision (it-is-not no) (it-is-not no') = refl

  in-region-reached : ∀ t (K : Region Ψ) v (values : Values-on H t K) natural (d : Whether (covers K Ψ id)) (f : covers K Ψ id ≡ true) → in-region-or H t K v values natural d ≡ values Ψ id f
  in-region-reached t K v values natural (it-is f') f = refl
  in-region-reached t K v values natural (it-is-not no) f = nothing-equal (no f)

  partly-id : ∀ {t} (x : Partly H t) → partly-shift x Ψ id ≡ x
  partly-id {t} (known-value h) = cong known-value (shift-id H Ψ id t h)
  partly-id {t} (unknown-value v K no values natural) = still-unknown (whether (covers K Ψ id))
    where
    still-unknown : (d : Whether (covers K Ψ id)) → in-region-or H t K (λ _ → v) values natural d ≡ unknown-value v K no values natural
    still-unknown (it-is f) = nothing-equal (no f)
    still-unknown (it-is-not _) = refl

partly-∘ : {Ψ : Cube} {A : Ty (cube Ψ) i} {H : Local Ψ i A} {t : Tm (cube Ψ) A} (x : Partly H t) → ∀ Φ (ρ : Φ ⇒ Ψ) Φ' (δ : Φ' ⇒ Φ) → partly-shift (partly-shift x Φ ρ) Φ' δ ≡ partly-shift x Φ' (ρ ∘ δ)
partly-∘ {Ψ = Ψ} {H = H} {t} (known-value h) Φ ρ Φ' δ = cong known-value (shift-∘ H Ψ id t h Φ ρ Φ' δ)
partly-∘ {H = H} {t} (unknown-value v K no values natural) Φ ρ Φ' δ =
  in-region-shift (H ∥ ρ) (t [ ρ ] refl) (K ∣ʳ ρ) (λ _ → v) (λ Φ' δ → values Φ' (ρ ∘ δ)) (λ Φ' δ → natural Φ' (ρ ∘ δ)) (whether (covers K Φ ρ)) Φ' δ (λ _ → v) (whether (covers K Φ' (ρ ∘ δ)))

partial : {Ψ : Cube} {A : Ty (cube Ψ) i} → Local Ψ i A → Local Ψ i A
partial H = local (λ Φ ρ t → Partly (H ∥ ρ) t) (λ Φ ρ t x → partly-shift x) (λ Φ ρ t x → partly-id (H ∥ ρ) x) (λ Φ ρ t x → partly-∘ x)

partial-completion : {Ψ : Cube} {A : Ty (cube Ψ) i} (H : Local Ψ i A) → Completion (partial H)
completed (partial-completion H) Φ ρ t P v = in-region-or (H ∥ ρ) t (known-on P) v (known P) (known-shift P) (whether (covers (known-on P) Φ id))
completed-shift (partial-completion H) Φ ρ t P v Φ' δ v' = in-region-shift (H ∥ ρ) t (known-on P) v (known P) (known-shift P) (whether (covers (known-on P) Φ id)) Φ' δ v' (whether (covers (known-on P) Φ' δ))
completed-reached (partial-completion H) Φ ρ t P v f = in-region-reached (H ∥ ρ) t (known-on P) v (known P) (known-shift P) (whether (covers (known-on P) Φ id)) f

-- Whether something is known already
is-known? : {Ψ : Cube} {A : Ty (cube Ψ) i} {H : Local Ψ i A} {t : Tm (cube Ψ) A} → Partly H t → Bool
is-known? (known-value _) = true
is-known? (unknown-value _ _ _ _ _) = false

is-known-stays : {Ψ : Cube} {A : Ty (cube Ψ) i} {H : Local Ψ i A} {t : Tm (cube Ψ) A} (x : Partly H t) → is-known? x ≡ true → ∀ Φ (ρ : Φ ⇒ Ψ) → is-known? (partly-shift x Φ ρ) ≡ true
is-known-stays (known-value _) e Φ ρ = refl

if-not-known : {Ψ : Cube} {A : Ty (cube Ψ) i} {H : Local Ψ i A} {t : Tm (cube Ψ) A} (x : Partly H t) → (is-known? x ≡ true → ⊥ᵖ) → Variables
if-not-known (known-value _) no = no-proof (no refl)
if-not-known (unknown-value v _ _ _ _) no = v

module _ {Ψ : Cube} {A : Ty (cube Ψ) i} (H : Local Ψ i A) where
  known-good : ∀ {t} → Good H t → Good (partial H) t
  known-good g = good (λ Φ ρ → known-value (val g Φ ρ)) (λ Φ ρ Φ' δ → cong known-value (val-shift g Φ ρ Φ' δ))

module _ {Ψ : Cube} {A : Ty (cube Ψ) i} (H : Local Ψ i A) where
  -- Results are asked about elements together with everything they become. What a result is does not matter here.
  module Results {ℓ} (R : ∀ Φ (ρ : Φ ⇒ Ψ) t → Good (partial (H ∥ ρ)) t → Set ℓ)
    (S : ∀ Φ (ρ : Φ ⇒ Ψ) t (g : Good (partial (H ∥ ρ)) t) → R Φ ρ t g → ∀ Φ' (δ : Φ' ⇒ Φ) → R Φ' (ρ ∘ δ) (t [ δ ] refl) (g ∣ᵍ δ)) where

    Results-on : ∀ Φ (ρ : Φ ⇒ Ψ) t (g : Good (partial (H ∥ ρ)) t) → Region Φ → Set ℓ
    Results-on Φ ρ t g K = ∀ Φ' (δ : Φ' ⇒ Φ) → covers K Φ' δ ≡ true → R Φ' (ρ ∘ δ) (t [ δ ] refl) (g ∣ᵍ δ)

    Belong : ∀ Φ (ρ : Φ ⇒ Ψ) t (g : Good (partial (H ∥ ρ)) t) (K : Region Φ) → Results-on Φ ρ t g K → Prop
    Belong Φ ρ t g K m = ∀ Φ' (δ : Φ' ⇒ Φ) f Φ'' (δ' : Φ'' ⇒ Φ') → S Φ' (ρ ∘ δ) (t [ δ ] refl) (g ∣ᵍ δ) (m Φ' δ f) Φ'' δ' ≡ m Φ'' (δ ∘ δ') (covers-stays K Φ' δ f Φ'' δ')

    record Completing : Set (lsuc ℓ ⊔ lev i) where
      field
        completed-from : Variables → ∀ Φ (ρ : Φ ⇒ Ψ) t g (K : Region Φ) (m : Results-on Φ ρ t g K) → Belong Φ ρ t g K m → R Φ ρ t g
        completed-from-shift : ∀ v Φ (ρ : Φ ⇒ Ψ) t g K m b Φ' (δ : Φ' ⇒ Φ) →
          S Φ ρ t g (completed-from v Φ ρ t g K m b) Φ' δ ≡ completed-from v Φ' (ρ ∘ δ) (t [ δ ] refl) (g ∣ᵍ δ) (K ∣ʳ δ) (λ Φ'' δ' → m Φ'' (δ ∘ δ')) (λ Φ'' δ' → b Φ'' (δ ∘ δ'))
        completed-from-reached : ∀ v Φ (ρ : Φ ⇒ Ψ) t g K m b (f : covers K Φ id ≡ true) → completed-from v Φ ρ t g K m b ≡ m Φ id f
    open Completing public

    module From (hᴹ : ∀ Φ (ρ : Φ ⇒ Ψ) t (g : Good (H ∥ ρ) t) → R Φ ρ t (known-good (H ∥ ρ) g))
      (h-shift : ∀ Φ (ρ : Φ ⇒ Ψ) t (g : Good (H ∥ ρ) t) Φ' (δ : Φ' ⇒ Φ) → S Φ ρ t (known-good (H ∥ ρ) g) (hᴹ Φ ρ t g) Φ' δ ≡ hᴹ Φ' (ρ ∘ δ) (t [ δ ] refl) (g ∣ᵍ δ))
      (C : Completing) where

      -- What the result at an element is
      data At-known Φ (ρ : Φ ⇒ Ψ) t (h : Good (H ∥ ρ) t) : ∀ g → R Φ ρ t g → Prop (lev i ⊔ ℓ) where
        at-known : At-known Φ ρ t h (known-good (H ∥ ρ) h) (hᴹ Φ ρ t h)

      data At-unknown Φ (ρ : Φ ⇒ Ψ) t g (K : Region Φ) (Q : ∀ Φ' (δ : Φ' ⇒ Φ) → covers K Φ' δ ≡ true → R Φ' (ρ ∘ δ) (t [ δ ] refl) (g ∣ᵍ δ) → Prop (lev i ⊔ ℓ)) : R Φ ρ t g → Prop (lev i ⊔ ℓ) where
        at-unknown : ∀ v m b → (∀ Φ' δ f → Q Φ' δ f (m Φ' δ f)) → At-unknown Φ ρ t g K Q (completed-from C v Φ ρ t g K m b)

      Is : ∀ Φ (ρ : Φ ⇒ Ψ) {t} → Partly (H ∥ ρ) t → ∀ g → R Φ ρ t g → Prop (lev i ⊔ ℓ)
      Is Φ ρ {t} (known-value h) g r = At-known Φ ρ t (spread (H ∥ ρ) h) g r
      Is Φ ρ {t} (unknown-value v K no values natural) g r = At-unknown Φ ρ t g K (λ Φ' δ f → Is Φ' (ρ ∘ δ) (values Φ' δ f) (g ∣ᵍ δ)) r

      only-one : ∀ Φ (ρ : Φ ⇒ Ψ) {t} (x : Partly (H ∥ ρ) t) g {r r'} → Is Φ ρ x g r → Is Φ ρ x g r' → r ≡ r'
      only-one Φ ρ (known-value h) g at-known at-known = refl
      only-one Φ ρ {t} (unknown-value _ K no values natural) g (at-unknown v m b q) (at-unknown v' m' b' q') =
        same-completed (pointwise λ Φ' → pointwise λ δ → on-proofs λ f → only-one Φ' (ρ ∘ δ) (values Φ' δ f) (g ∣ᵍ δ) (q Φ' δ f) (q' Φ' δ f))
        where
        same-completed : ∀ {m m' b b'} → m ≡ m' → completed-from C v Φ ρ t g K m b ≡ completed-from C v Φ ρ t g K m' b'
        same-completed refl = refl

      is-same : ∀ {Φ} {ρ : Φ ⇒ Ψ} {t} {x y : Partly (H ∥ ρ) t} {g r r'} → x ≡ y → r ≡ r' → Is Φ ρ x g r → Is Φ ρ y g r'
      is-same refl refl q = q

      is-known : ∀ {Φ} {ρ : Φ ⇒ Ψ} {t} (h : holds H Φ ρ t) {g} → spread (H ∥ ρ) h ≡ g → Is Φ ρ (known-value h) (known-good (H ∥ ρ) g) (hᴹ Φ ρ t g)
      is-known h refl = at-known

      is-shifted : ∀ Φ (ρ : Φ ⇒ Ψ) {t} (x : Partly (H ∥ ρ) t) g {r} → Is Φ ρ x g r → ∀ Φ' (δ : Φ' ⇒ Φ) → Is Φ' (ρ ∘ δ) (partly-shift x Φ' δ) (g ∣ᵍ δ) (S Φ ρ t g r Φ' δ)
      is-shifted Φ ρ {t} (known-value h) g at-known Φ' δ = is-same refl (sym (h-shift Φ ρ t (spread (H ∥ ρ) h) Φ' δ)) (is-known (shift H Φ ρ t h Φ' δ) (spread-val (spread (H ∥ ρ) h ∣ᵍ δ)))
      is-shifted Φ ρ {t} (unknown-value _ K no values natural) g (at-unknown v m b q) Φ' δ = by (whether (covers K Φ' δ))
        where
        moved : completed-from C v Φ' (ρ ∘ δ) (t [ δ ] refl) (g ∣ᵍ δ) (K ∣ʳ δ) (λ Φ'' δ' → m Φ'' (δ ∘ δ')) (λ Φ'' δ' → b Φ'' (δ ∘ δ')) ≡ S Φ ρ t g (completed-from C v Φ ρ t g K m b) Φ' δ
        moved = sym (completed-from-shift C v Φ ρ t g K m b Φ' δ)
        by : (d : Whether (covers K Φ' δ)) → Is Φ' (ρ ∘ δ) (in-region-or (H ∥ (ρ ∘ δ)) (t [ δ ] refl) (K ∣ʳ δ) (λ _ → v) (λ Φ'' δ' → values Φ'' (δ ∘ δ')) (λ Φ'' δ' → natural Φ'' (δ ∘ δ')) d) (g ∣ᵍ δ) (S Φ ρ t g (completed-from C v Φ ρ t g K m b) Φ' δ)
        by (it-is f) = is-same refl (trans (sym (completed-from-reached C v Φ' (ρ ∘ δ) (t [ δ ] refl) (g ∣ᵍ δ) (K ∣ʳ δ) _ _ f)) moved) (q Φ' δ f)
        by (it-is-not no') = is-same {x = unknown-value v (K ∣ʳ δ) no' (λ Φ'' δ' → values Φ'' (δ ∘ δ')) (λ Φ'' δ' → natural Φ'' (δ ∘ δ'))} {g = g ∣ᵍ δ} refl moved
          (at-unknown {K = K ∣ʳ δ} {λ Φ'' δ' f → Is Φ'' (ρ ∘ δ ∘ δ') (values Φ'' (δ ∘ δ') f) (g ∣ᵍ (δ ∘ δ'))} v (λ Φ'' δ' → m Φ'' (δ ∘ δ')) (λ Φ'' δ' → b Φ'' (δ ∘ δ')) (λ Φ'' δ' f → q Φ'' (δ ∘ δ') f))

      record Found Φ (ρ : Φ ⇒ Ψ) {t} (x : Partly (H ∥ ρ) t) g : Set (lev i ⊔ ℓ) where
        constructor found
        field
          result : R Φ ρ t g
          result-is : Is Φ ρ x g result
      open Found

      found-at : ∀ {Φ} {ρ : Φ ⇒ Ψ} {t} {x : Partly (H ∥ ρ) t} {g h} → g ≡ h → Found Φ ρ x g → Found Φ ρ x h
      found-at {Φ} {ρ} {t} {x} e (found r q) = found (carry₀ (λ h _ → R Φ ρ t h) r e) (carried e)
        where
        carried : ∀ {h} (e : _ ≡ h) → Is Φ ρ x h (carry₀ (λ h _ → R Φ ρ t h) r e)
        carried refl = q

      every-result : ∀ Φ (ρ : Φ ⇒ Ψ) {t} (x : Partly (H ∥ ρ) t) → Found Φ ρ x (spread (partial (H ∥ ρ)) x)
      every-result Φ ρ {t} (known-value h) = found (hᴹ Φ ρ t (spread (H ∥ ρ) h)) at-known
      every-result Φ ρ {t} (unknown-value v K no values natural) = found (completed-from C v Φ ρ t g K (λ Φ' δ f → result (found-there Φ' δ f)) belong) (at-unknown v _ belong λ Φ' δ f → result-is (found-there Φ' δ f))
        where
        g = spread (partial (H ∥ ρ)) (unknown-value v K no values natural)
        becomes : ∀ Φ' (δ : Φ' ⇒ Φ) (f : covers K Φ' δ ≡ true) → spread (partial (H ∥ (ρ ∘ δ))) (values Φ' δ f) ≡ g ∣ᵍ δ
        becomes Φ' δ f = trans (cong (spread (partial (H ∥ (ρ ∘ δ)))) (sym (in-region-reached (H ∥ (ρ ∘ δ)) (t [ δ ] refl) (K ∣ʳ δ) (λ _ → v) _ (λ Φ'' δ' → natural Φ'' (δ ∘ δ')) (whether (covers K Φ' δ)) f))) (spread-val (g ∣ᵍ δ))
        found-there : ∀ Φ' (δ : Φ' ⇒ Φ) (f : covers K Φ' δ ≡ true) → Found Φ' (ρ ∘ δ) (values Φ' δ f) (g ∣ᵍ δ)
        found-there Φ' δ f = found-at (becomes Φ' δ f) (every-result Φ' (ρ ∘ δ) (values Φ' δ f))
        belong : Belong Φ ρ t g K (λ Φ' δ f → result (found-there Φ' δ f))
        belong Φ' δ f Φ'' δ' = only-one Φ'' (ρ ∘ δ ∘ δ') (values Φ'' (δ ∘ δ') f') (g ∣ᵍ (δ ∘ δ'))
            (is-same (natural Φ' δ f Φ'' δ') refl (is-shifted Φ' (ρ ∘ δ) (values Φ' δ f) (g ∣ᵍ δ) (result-is (found-there Φ' δ f)) Φ'' δ')) (result-is (found-there Φ'' (δ ∘ δ') f'))
          where
          f' = covers-stays K Φ' δ f Φ'' δ'

      given : ∀ Φ (ρ : Φ ⇒ Ψ) {t} (g : Good (partial (H ∥ ρ)) t) → Found Φ ρ (val g Φ id) g
      given Φ ρ g = found-at (spread-val g) (every-result Φ ρ (val g Φ id))

      result-at : ∀ Φ (ρ : Φ ⇒ Ψ) {t} (g : Good (partial (H ∥ ρ)) t) → R Φ ρ t g
      result-at Φ ρ g = result (given Φ ρ g)

      result-at-is : ∀ Φ (ρ : Φ ⇒ Ψ) {t} (g : Good (partial (H ∥ ρ)) t) → Is Φ ρ (val g Φ id) g (result-at Φ ρ g)
      result-at-is Φ ρ g = result-is (given Φ ρ g)

      result-at-shift : ∀ Φ (ρ : Φ ⇒ Ψ) {t} (g : Good (partial (H ∥ ρ)) t) Φ' (δ : Φ' ⇒ Φ) → S Φ ρ t g (result-at Φ ρ g) Φ' δ ≡ result-at Φ' (ρ ∘ δ) (g ∣ᵍ δ)
      result-at-shift Φ ρ g Φ' δ = only-one Φ' (ρ ∘ δ) (val g Φ' δ) (g ∣ᵍ δ) (is-same (val-shift g Φ id Φ' δ) refl (is-shifted Φ ρ (val g Φ id) g (result-at-is Φ ρ g) Φ' δ)) (result-at-is Φ' (ρ ∘ δ) (g ∣ᵍ δ))

      result-at-known : ∀ Φ (ρ : Φ ⇒ Ψ) {t} (g : Good (H ∥ ρ) t) → result-at Φ ρ (known-good (H ∥ ρ) g) ≡ hᴹ Φ ρ t g
      result-at-known Φ ρ {t} g = only-one Φ ρ (known-value (val g Φ id)) (known-good (H ∥ ρ) g) (result-at-is Φ ρ (known-good (H ∥ ρ) g)) (is-known (val g Φ id) (spread-val g))

-- Starting from a replaced cube gives the same results.
module Later {ℓ} {Ψ : Cube} {A : Ty (cube Ψ) i} (H : Local Ψ i A) (R : ∀ Φ (ρ : Φ ⇒ Ψ) t → Good (partial (H ∥ ρ)) t → Set ℓ)
  (S : ∀ Φ (ρ : Φ ⇒ Ψ) t (g : Good (partial (H ∥ ρ)) t) → R Φ ρ t g → ∀ Φ' (δ : Φ' ⇒ Φ) → R Φ' (ρ ∘ δ) (t [ δ ] refl) (g ∣ᵍ δ))
  (open Results H R S)
  (hᴹ : ∀ Φ (ρ : Φ ⇒ Ψ) t (g : Good (H ∥ ρ) t) → R Φ ρ t (known-good (H ∥ ρ) g))
  (h-shift : ∀ Φ (ρ : Φ ⇒ Ψ) t (g : Good (H ∥ ρ) t) Φ' (δ : Φ' ⇒ Φ) → S Φ ρ t (known-good (H ∥ ρ) g) (hᴹ Φ ρ t g) Φ' δ ≡ hᴹ Φ' (ρ ∘ δ) (t [ δ ] refl) (g ∣ᵍ δ))
  (C : Completing) {Φ₀ : Cube} (ρ₀ : Φ₀ ⇒ Ψ) where

  open From hᴹ h-shift C
  module There = Results (H ∥ ρ₀) (λ Φ ρ → R Φ (ρ₀ ∘ ρ)) (λ Φ ρ → S Φ (ρ₀ ∘ ρ))
  module FromThere = There.From (λ Φ ρ → hᴹ Φ (ρ₀ ∘ ρ)) (λ Φ ρ → h-shift Φ (ρ₀ ∘ ρ))
    (record { completed-from = λ v Φ ρ → completed-from C v Φ (ρ₀ ∘ ρ) ; completed-from-shift = λ v Φ ρ → completed-from-shift C v Φ (ρ₀ ∘ ρ) ; completed-from-reached = λ v Φ ρ → completed-from-reached C v Φ (ρ₀ ∘ ρ) })

  from-there : ∀ Φ (ρ : Φ ⇒ Φ₀) {t} (x : Partly (H ∥ (ρ₀ ∘ ρ)) t) g {r} → FromThere.Is Φ ρ x g r → Is Φ (ρ₀ ∘ ρ) x g r
  from-there Φ ρ (known-value h) g FromThere.at-known = at-known
  from-there Φ ρ (unknown-value _ K no values natural) g (FromThere.at-unknown v m b q) = at-unknown v m b λ Φ' δ f → from-there Φ' (ρ ∘ δ) (values Φ' δ f) (g ∣ᵍ δ) (q Φ' δ f)

  same-results : ∀ Φ (ρ : Φ ⇒ Φ₀) {t} (g : Good (partial (H ∥ (ρ₀ ∘ ρ))) t) → result-at Φ (ρ₀ ∘ ρ) g ≡ FromThere.result-at Φ ρ g
  same-results Φ ρ g = only-one Φ (ρ₀ ∘ ρ) (val g Φ id) g (result-at-is Φ (ρ₀ ∘ ρ) g) (from-there Φ ρ (val g Φ id) g (FromThere.result-at-is Φ ρ g))

-- The results depend only on the results where the value is known.
module _ {ℓ} {Ψ : Cube} {A : Ty (cube Ψ) i} (H : Local Ψ i A) (R : ∀ Φ (ρ : Φ ⇒ Ψ) t → Good (partial (H ∥ ρ)) t → Set ℓ)
  (S : ∀ Φ (ρ : Φ ⇒ Ψ) t (g : Good (partial (H ∥ ρ)) t) → R Φ ρ t g → ∀ Φ' (δ : Φ' ⇒ Φ) → R Φ' (ρ ∘ δ) (t [ δ ] refl) (g ∣ᵍ δ)) (open Results H R S) (C : Completing) where
  private
    From-known : Set _
    From-known = ∀ Φ (ρ : Φ ⇒ Ψ) t (g : Good (H ∥ ρ) t) → R Φ ρ t (known-good (H ∥ ρ) g)

    Shifts : From-known → Prop _
    Shifts h = ∀ Φ (ρ : Φ ⇒ Ψ) t (g : Good (H ∥ ρ) t) Φ' (δ : Φ' ⇒ Φ) → S Φ ρ t (known-good (H ∥ ρ) g) (h Φ ρ t g) Φ' δ ≡ h Φ' (ρ ∘ δ) (t [ δ ] refl) (g ∣ᵍ δ)

    same-from : ∀ {h h' : From-known} {k : Shifts h} {k' : Shifts h'} → h ≡ h' → ∀ Φ (ρ : Φ ⇒ Ψ) {t} (g : Good (partial (H ∥ ρ)) t) → From.result-at h k C Φ ρ g ≡ From.result-at h' k' C Φ ρ g
    same-from refl Φ ρ g = refl

  same-known-results : ∀ {h h' : From-known} {k : Shifts h} {k' : Shifts h'} → (∀ Φ ρ t g → h Φ ρ t g ≡ h' Φ ρ t g) → ∀ Φ (ρ : Φ ⇒ Ψ) {t} (g : Good (partial (H ∥ ρ)) t) → From.result-at h k C Φ ρ g ≡ From.result-at h' k' C Φ ρ g
  same-known-results {h} {h'} {k} {k'} e = same-from {h} {h'} {k} {k'} (pointwise λ Φ → pointwise λ ρ → pointwise λ t → pointwise λ g → e Φ ρ t g)
