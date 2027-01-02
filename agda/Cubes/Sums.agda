module Cubes.Sums (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Sums
open import Model.Sorts using (Σω; fst; snd; _,_; fstω)
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Cubes.Partial Variables
open import Cubes.Kan Variables using (part)
open import Cubes.KanTypes Variables using (Tyᴷ; raw; _[_]ᴷ; complete-at; complete-at-shift; complete-at-reached)

-- The elements of a sum over a cube that come from one of its two types.
-- They are recorded together with everything they become, so that replacing places is strict.
data Either {Ψ : Cube} {A B : Ty (cube Ψ) i} (L : Local Ψ i A) (K : Local Ψ i B) : Tm (cube Ψ) (Sum A B) → Set (lev i) where
  from-inl : {t : Tm (cube Ψ) A} → Good L t → Either L K (inl t refl)
  from-inr : {t : Tm (cube Ψ) B} → Good K t → Either L K (inr t refl)

either-shift : {Ψ : Cube} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} {u : Tm (cube Ψ) (Sum A B)} → Either L K u → ∀ Φ (ρ : Φ ⇒ Ψ) → Either (L ∥ ρ) (K ∥ ρ) (u [ ρ ] refl)
either-shift (from-inl g) Φ ρ = from-inl (g ∣ᵍ ρ)
either-shift (from-inr g) Φ ρ = from-inr (g ∣ᵍ ρ)

either-id : {Ψ : Cube} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} {u : Tm (cube Ψ) (Sum A B)} (v : Either L K u) → either-shift v Ψ id ≡ v
either-id (from-inl g) = refl
either-id (from-inr g) = refl

either-∘ : {Ψ : Cube} {A B : Ty (cube Ψ) i} {L : Local Ψ i A} {K : Local Ψ i B} {u : Tm (cube Ψ) (Sum A B)} (v : Either L K u) → ∀ Φ (ρ : Φ ⇒ Ψ) Φ' (ρ' : Φ' ⇒ Φ) → either-shift {L = L ∥ ρ} {K ∥ ρ} (either-shift v Φ ρ) Φ' ρ' ≡ either-shift v Φ' (ρ ∘ ρ')
either-∘ (from-inl g) Φ ρ Φ' ρ' = refl
either-∘ (from-inr g) Φ ρ Φ' ρ' = refl

either : {Ψ : Cube} {A B : Ty (cube Ψ) i} → Local Ψ i A → Local Ψ i B → Local Ψ i (Sum A B)
either L K = local (λ Φ ρ → Either (L ∥ ρ) (K ∥ ρ)) (λ Φ ρ u v → either-shift v) (λ Φ ρ u v → either-id v) (λ Φ ρ u v → either-∘ v)

-- An element of a sum comes from one of the two types, if it is known.
Sumᶜ : {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} → Tyᴹ Γᴹ i A → Tyᴹ Γᴹ i B → Tyᴹ Γᴹ i (Sum A B)
Sumᶜ Aᴹ Bᴹ = ty (λ Ψ γ x → Partly (either (here Aᴹ x) (here Bᴹ x))) (λ Ψ γ x u v → partly-shift v) (λ Ψ γ x u v → partly-id (either (here Aᴹ x) (here Bᴹ x)) v) (λ Ψ γ x u v → partly-∘ v)

module _ {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ Γᴹ i B} where

  inlᶜ : {t : Tm Γ A} → Tmᴹ Γᴹ Aᴹ t → Tmᴹ Γᴹ (Sumᶜ Aᴹ Bᴹ) (inl t refl)
  inlᶜ tᴹ = tm (λ Ψ γ x → known-value (from-inl (values tᴹ x))) (λ _ _ _ _ _ → refl)

  inrᶜ : {t : Tm Γ B} → Tmᴹ Γᴹ Bᴹ t → Tmᴹ Γᴹ (Sumᶜ Aᴹ Bᴹ) (inr t refl)
  inrᶜ tᴹ = tm (λ Ψ γ x → known-value (from-inr (values tᴹ x))) (λ _ _ _ _ _ → refl)

module _ {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} (Aᴹ : Tyᴹ Γᴹ i A) (Bᴹ : Tyᴹ Γᴹ i B) {P : Ty (Γ ▷ Sum A B) j} (Pᴷ : Tyᴷ (Γᴹ ▷ᴹ Sumᶜ Aᴹ Bᴹ) j P) where
  private
    Pᴹ = raw Pᴷ

  onto-inl : Subᴹ (Γᴹ ▷ᴹ Aᴹ) (Γᴹ ▷ᴹ Sumᶜ Aᴹ Bᴹ) to-inl
  onto-inl = pairᶜ {Aᴹ = Sumᶜ Aᴹ Bᴹ} (pᶜ {Aᴹ = Aᴹ}) (inlᶜ {Aᴹ = Aᴹ [ pᶜ {Aᴹ = Aᴹ} ]ᶜ} {Bᴹ [ pᶜ {Aᴹ = Aᴹ} ]ᶜ} (newestᶜ {Aᴹ = Aᴹ})) refl

  onto-inr : Subᴹ (Γᴹ ▷ᴹ Bᴹ) (Γᴹ ▷ᴹ Sumᶜ Aᴹ Bᴹ) to-inr
  onto-inr = pairᶜ {Aᴹ = Sumᶜ Aᴹ Bᴹ} (pᶜ {Aᴹ = Bᴹ}) (inrᶜ {Aᴹ = Aᴹ [ pᶜ {Aᴹ = Bᴹ} ]ᶜ} {Bᴹ [ pᶜ {Aᴹ = Bᴹ} ]ᶜ} (newestᶜ {Aᴹ = Bᴹ})) refl

  module _ {l : Tm (Γ ▷ A) (P [ to-inl ]T)} {r : Tm (Γ ▷ B) (P [ to-inr ]T)} (lᴹ : Tmᴹ (Γᴹ ▷ᴹ Aᴹ) (Pᴹ [ onto-inl ]ᶜ) l) (rᴹ : Tmᴹ (Γᴹ ▷ᴹ Bᴹ) (Pᴹ [ onto-inr ]ᶜ) r) where

    -- What is said about the result at an element of the sum
    Result : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) u → Good (here (Sumᶜ Aᴹ Bᴹ) x) u → Set (lev j)
    Result {Ψ} {γ} x u g = of Pᴹ Ψ (γ , u [ refl ]) (whole {Aᴹ = Sumᶜ Aᴹ Bᴹ} (x , g))
      (cases {A = A [ γ ]T} {B [ γ ]T} (P [ γ ↑ ]T) (l [ γ ↑ ] refl) (r [ γ ↑ ] refl) u refl)

    result-shift : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) u g → Result x u g → ∀ Φ (ρ : Φ ⇒ Ψ) → Result (x ∣ ρ) (u [ ρ ] refl) (g ∣ᵍ ρ)
    result-shift {Ψ} {γ} x u g = of-shift Pᴹ Ψ (γ , u [ refl ]) (whole {Aᴹ = Sumᶜ Aᴹ Bᴹ} (x , g)) _

    -- What is known about an element, over its own cube
    Known-at : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) → Local Ψ i (Sum (A [ γ ]T) (B [ γ ]T))
    Known-at x = either (here Aᴹ x) (here Bᴹ x)

    KnownResult : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) u → Good (Known-at x) u → Set (lev j)
    KnownResult x u g = Result x u (known-good (Known-at x) g)

    by-side : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) {u} (v : Either (here Aᴹ x) (here Bᴹ x) u) → KnownResult x u (spread (Known-at x) v)
    by-side {Ψ} {γ} x (from-inl {t} g) = value lᴹ Ψ (γ , t [ refl ]) (whole {Aᴹ = Aᴹ} (x , g))
    by-side {Ψ} {γ} x (from-inr {t} g) = value rᴹ Ψ (γ , t [ refl ]) (whole {Aᴹ = Bᴹ} (x , g))

    result-along : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) {u} {g h : Good (Known-at x) u} → g ≡ h → KnownResult x u g → KnownResult x u h
    result-along x {u} e v = carry₀ (λ h _ → KnownResult x u h) v e

    by-known : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) {u} (g : Good (Known-at x) u) → KnownResult x u g
    by-known {Ψ} x g = result-along x (spread-val g) (by-side x (val g Ψ id))

    by-side-shift : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) {u} (v : Either (here Aᴹ x) (here Bᴹ x) u) Φ (ρ : Φ ⇒ Ψ) →
      result-shift x u (known-good (Known-at x) (spread (Known-at x) v)) (by-side x v) Φ ρ ≡ by-known (x ∣ ρ) (spread (Known-at x) v ∣ᵍ ρ)
    by-side-shift {Ψ} {γ} x (from-inl {t} g) Φ ρ = value-shift lᴹ Ψ (γ , t [ refl ]) (whole {Aᴹ = Aᴹ} (x , g)) Φ ρ
    by-side-shift {Ψ} {γ} x (from-inr {t} g) Φ ρ = value-shift rᴹ Ψ (γ , t [ refl ]) (whole {Aᴹ = Bᴹ} (x , g)) Φ ρ

    by-known-shift : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) {u} (g : Good (Known-at x) u) Φ (ρ : Φ ⇒ Ψ) → result-shift x u (known-good (Known-at x) g) (by-known x g) Φ ρ ≡ by-known (x ∣ ρ) (g ∣ᵍ ρ)
    by-known-shift {Ψ} x {u} g Φ ρ = moved (val g Ψ id) (spread-val g)
      where
      moved : (v : Either (here Aᴹ x) (here Bᴹ x) u) {h : Good (Known-at x) u} (e : spread (Known-at x) v ≡ h) →
        result-shift x u (known-good (Known-at x) h) (result-along x e (by-side x v)) Φ ρ ≡ by-known (x ∣ ρ) (h ∣ᵍ ρ)
      moved v refl = by-side-shift x v Φ ρ

    -- The result at an element about which nothing is known is completed from what is known about it.
    module At {Ψ : Cube} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) where
      module AtElement = Results (Known-at x) (λ Φ ρ → Result (x ∣ ρ)) (λ Φ ρ u g → result-shift (x ∣ ρ) u g)

      completing : AtElement.Completing
      completing = record
        { completed-from = λ v Φ ρ u g K m b → complete-at Pᴷ v (whole {Aᴹ = Sumᶜ Aᴹ Bᴹ} ((x ∣ ρ) , g)) _ (part K m b)
        ; completed-from-shift = λ v Φ ρ u g K m b → complete-at-shift Pᴷ v (whole {Aᴹ = Sumᶜ Aᴹ Bᴹ} ((x ∣ ρ) , g)) _ (part K m b)
        ; completed-from-reached = λ v Φ ρ u g K m b → complete-at-reached Pᴷ v (whole {Aᴹ = Sumᶜ Aᴹ Bᴹ} ((x ∣ ρ) , g)) _ (part K m b)
        }

      module Every = AtElement.From (λ Φ ρ u g → by-known (x ∣ ρ) g) (λ Φ ρ u g → by-known-shift (x ∣ ρ) g) completing
      module Onward = Later (Known-at x) (λ Φ ρ → Result (x ∣ ρ)) (λ Φ ρ u g → result-shift (x ∣ ρ) u g) (λ Φ ρ u g → by-known (x ∣ ρ) g) (λ Φ ρ u g → by-known-shift (x ∣ ρ) g) completing

    by-element : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) {u} (g : Good (here (Sumᶜ Aᴹ Bᴹ) x) u) → Result x u g
    by-element {Ψ} x g = At.Every.result-at x Ψ id g

    by-element-shift : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) {u} (g : Good (here (Sumᶜ Aᴹ Bᴹ) x) u) Φ (ρ : Φ ⇒ Ψ) → result-shift x u g (by-element x g) Φ ρ ≡ by-element (x ∣ ρ) (g ∣ᵍ ρ)
    by-element-shift {Ψ} x g Φ ρ = trans (At.Every.result-at-shift x Ψ id g Φ ρ) (At.Onward.same-results x ρ Φ id (g ∣ᵍ ρ))

    by-element-known : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) {u} (g : Good (Known-at x) u) → by-element x (known-good (Known-at x) g) ≡ by-known x g
    by-element-known {Ψ} x g = At.Every.result-at-known x Ψ id g

    casesᶜ : {u : Tm Γ (Sum A B)} (uᴹ : Tmᴹ Γᴹ (Sumᶜ Aᴹ Bᴹ) u) → Tmᴹ Γᴹ (Pᴹ [ one uᴹ refl ]ᶜ) (cases P l r u refl)
    casesᶜ uᴹ = tm (λ Ψ γ x → by-element x (values uᴹ x)) (λ Ψ γ x Φ ρ → by-element-shift x (values uᴹ x) Φ ρ)

    casesᶜ-inl : {t : Tm Γ A} (tᴹ : Tmᴹ Γᴹ Aᴹ t) → ∀ Ψ γ (x : Elem Γᴹ Ψ γ) → value (casesᶜ (inlᶜ {Aᴹ = Aᴹ} {Bᴹ} tᴹ)) Ψ γ x ≡ value lᴹ Ψ (γ , t [ γ ] refl [ refl ]) (whole {Aᴹ = Aᴹ} (x , values tᴹ x))
    casesᶜ-inl tᴹ Ψ γ x = by-element-known x (spread (Known-at x) (from-inl (values tᴹ x)))

    casesᶜ-inr : {t : Tm Γ B} (tᴹ : Tmᴹ Γᴹ Bᴹ t) → ∀ Ψ γ (x : Elem Γᴹ Ψ γ) → value (casesᶜ (inrᶜ {Aᴹ = Aᴹ} {Bᴹ} tᴹ)) Ψ γ x ≡ value rᴹ Ψ (γ , t [ γ ] refl [ refl ]) (whole {Aᴹ = Bᴹ} (x , values tᴹ x))
    casesᶜ-inr tᴹ Ψ γ x = by-element-known x (spread (Known-at x) (from-inr (values tᴹ x)))

-- The result at an element of a sum stays the same in a replaced context.
module _ {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {A B : Ty Γ i} (Aᴹ : Tyᴹ Γᴹ i A) (Bᴹ : Tyᴹ Γᴹ i B) {P : Ty (Γ ▷ Sum A B) j} (Pᴷ : Tyᴷ (Γᴹ ▷ᴹ Sumᶜ Aᴹ Bᴹ) j P)
    {l : Tm (Γ ▷ A) (P [ to-inl ]T)} {r : Tm (Γ ▷ B) (P [ to-inr ]T)} (lᴹ : Tmᴹ (Γᴹ ▷ᴹ Aᴹ) (raw Pᴷ [ onto-inl Aᴹ Bᴹ Pᴷ ]ᶜ) l) (rᴹ : Tmᴹ (Γᴹ ▷ᴹ Bᴹ) (raw Pᴷ [ onto-inr Aᴹ Bᴹ Pᴷ ]ᶜ) r) {σ : Sub Δ Γ} (σᴹ : Subᴹ Δᴹ Γᴹ σ) where
  Aᵈ = Aᴹ [ σᴹ ]ᶜ
  Bᵈ = Bᴹ [ σᴹ ]ᶜ
  Pᵈ = Pᴷ [ up (Sumᶜ Aᴹ Bᴹ) σᴹ refl ]ᴷ
  lᵈ = pulled {Aᴹ = raw Pᴷ [ onto-inl Aᴹ Bᴹ Pᴷ ]ᶜ} lᴹ (up Aᴹ σᴹ refl)
  rᵈ = pulled {Aᴹ = raw Pᴷ [ onto-inr Aᴹ Bᴹ Pᴷ ]ᶜ} rᴹ (up Bᴹ σᴹ refl)

  by-side-moved : ∀ {Ψ} {γ : Sub (cube Ψ) Δ} (x : Elem Δᴹ Ψ γ) {u} (v : Either (here Aᴹ (go σᴹ x)) (here Bᴹ (go σᴹ x)) u) → by-side Aᴹ Bᴹ Pᴷ lᴹ rᴹ (go σᴹ x) v ≡ by-side Aᵈ Bᵈ Pᵈ lᵈ rᵈ x v
  by-side-moved x (from-inl g) = refl
  by-side-moved x (from-inr g) = refl

  by-known-moved : ∀ {Ψ} {γ : Sub (cube Ψ) Δ} (x : Elem Δᴹ Ψ γ) {u} (g : Good (either (here Aᴹ (go σᴹ x)) (here Bᴹ (go σᴹ x))) u) → by-known Aᴹ Bᴹ Pᴷ lᴹ rᴹ (go σᴹ x) g ≡ by-known Aᵈ Bᵈ Pᵈ lᵈ rᵈ x g
  by-known-moved {Ψ} x g = cong (result-along Aᴹ Bᴹ Pᴷ lᴹ rᴹ (go σᴹ x) (spread-val g)) (by-side-moved x (val g Ψ id))

  by-element-moved : ∀ {Ψ} {γ : Sub (cube Ψ) Δ} (x : Elem Δᴹ Ψ γ) {u} (g : Good (here (Sumᶜ Aᴹ Bᴹ) (go σᴹ x)) u) → by-element Aᴹ Bᴹ Pᴷ lᴹ rᴹ (go σᴹ x) g ≡ by-element Aᵈ Bᵈ Pᵈ lᵈ rᵈ x g
  by-element-moved {Ψ} x g = same-known-results (either (here Aᴹ (go σᴹ x)) (here Bᴹ (go σᴹ x))) _ _ (At.completing Aᴹ Bᴹ Pᴷ lᴹ rᴹ (go σᴹ x)) (λ Φ ρ u g → by-known-moved (x ∣ ρ) g) Ψ id g
