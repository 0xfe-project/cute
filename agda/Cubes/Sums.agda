module Cubes.Sums where

open import Equality
open import Syntax.Contexts
open import Syntax.Sums
open import Model.Sorts using (Σω; fst; snd; _,_; fstω)
open import Cubes.Base
open import Cubes.Contexts
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Model.Sums sorts substitutions contexts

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

Sumᶜ : {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} → Tyᴹ Γᴹ i A → Tyᴹ Γᴹ i B → Tyᴹ Γᴹ i (Sum A B)
Sumᶜ Aᴹ Bᴹ = ty (λ Ψ γ x → Either (here Aᴹ x) (here Bᴹ x)) (λ Ψ γ x u v → either-shift v) (λ Ψ γ x u v → either-id v) (λ Ψ γ x u v → either-∘ v)

module _ {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} {Aᴹ : Tyᴹ Γᴹ i A} {Bᴹ : Tyᴹ Γᴹ i B} where

  inlᶜ : {t : Tm Γ A} → Tmᴹ Γᴹ Aᴹ t → Tmᴹ Γᴹ (Sumᶜ Aᴹ Bᴹ) (inl t refl)
  inlᶜ tᴹ = tm (λ Ψ γ x → from-inl (values tᴹ x)) (λ _ _ _ _ _ → refl)

  inrᶜ : {t : Tm Γ B} → Tmᴹ Γᴹ Bᴹ t → Tmᴹ Γᴹ (Sumᶜ Aᴹ Bᴹ) (inr t refl)
  inrᶜ tᴹ = tm (λ Ψ γ x → from-inr (values tᴹ x)) (λ _ _ _ _ _ → refl)

module _ {Γᴹ : Conᴹ Γ} {A B : Ty Γ i} (Aᴹ : Tyᴹ Γᴹ i A) (Bᴹ : Tyᴹ Γᴹ i B) {P : Ty (Γ ▷ Sum A B) j} (Pᴹ : Tyᴹ (Γᴹ ▷ᴹ Sumᶜ Aᴹ Bᴹ) j P) where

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

    by-side : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) {u} (v : Either (here Aᴹ x) (here Bᴹ x) u) → Result x u (spread (here (Sumᶜ Aᴹ Bᴹ) x) v)
    by-side {Ψ} {γ} x (from-inl {t} g) = value lᴹ Ψ (γ , t [ refl ]) (whole {Aᴹ = Aᴹ} (x , g))
    by-side {Ψ} {γ} x (from-inr {t} g) = value rᴹ Ψ (γ , t [ refl ]) (whole {Aᴹ = Bᴹ} (x , g))

    result-along : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) {u} {g h : Good (here (Sumᶜ Aᴹ Bᴹ) x) u} → g ≡ h → Result x u g → Result x u h
    result-along x {u} e v = carry₀ (λ h _ → Result x u h) v e

    by-element : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) {u} (g : Good (here (Sumᶜ Aᴹ Bᴹ) x) u) → Result x u g
    by-element {Ψ} x g = result-along x (spread-val g) (by-side x (val g Ψ id))

    by-side-shift : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) {u} (v : Either (here Aᴹ x) (here Bᴹ x) u) Φ (ρ : Φ ⇒ Ψ) →
      result-shift x u (spread (here (Sumᶜ Aᴹ Bᴹ) x) v) (by-side x v) Φ ρ ≡ by-element (x ∣ ρ) (spread (here (Sumᶜ Aᴹ Bᴹ) x) v ∣ᵍ ρ)
    by-side-shift {Ψ} {γ} x (from-inl {t} g) Φ ρ = value-shift lᴹ Ψ (γ , t [ refl ]) (whole {Aᴹ = Aᴹ} (x , g)) Φ ρ
    by-side-shift {Ψ} {γ} x (from-inr {t} g) Φ ρ = value-shift rᴹ Ψ (γ , t [ refl ]) (whole {Aᴹ = Bᴹ} (x , g)) Φ ρ

    by-element-shift : ∀ {Ψ} {γ : Sub (cube Ψ) Γ} (x : Elem Γᴹ Ψ γ) {u} (g : Good (here (Sumᶜ Aᴹ Bᴹ) x) u) Φ (ρ : Φ ⇒ Ψ) → result-shift x u g (by-element x g) Φ ρ ≡ by-element (x ∣ ρ) (g ∣ᵍ ρ)
    by-element-shift {Ψ} x {u} g Φ ρ = moved (val g Ψ id) (spread-val g)
      where
      moved : (v : Either (here Aᴹ x) (here Bᴹ x) u) {h : Good (here (Sumᶜ Aᴹ Bᴹ) x) u} (e : spread (here (Sumᶜ Aᴹ Bᴹ) x) v ≡ h) →
        result-shift x u h (result-along x e (by-side x v)) Φ ρ ≡ by-element (x ∣ ρ) (h ∣ᵍ ρ)
      moved v refl = by-side-shift x v Φ ρ

    casesᶜ : {u : Tm Γ (Sum A B)} (uᴹ : Tmᴹ Γᴹ (Sumᶜ Aᴹ Bᴹ) u) → Tmᴹ Γᴹ (Pᴹ [ one uᴹ refl ]ᶜ) (cases P l r u refl)
    casesᶜ uᴹ = tm (λ Ψ γ x → by-element x (values uᴹ x)) (λ Ψ γ x Φ ρ → by-element-shift x (values uᴹ x) Φ ρ)

-- The result at an element of a sum stays the same in a replaced context.
module _ {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {A B : Ty Γ i} (Aᴹ : Tyᴹ Γᴹ i A) (Bᴹ : Tyᴹ Γᴹ i B) {P : Ty (Γ ▷ Sum A B) j} (Pᴹ : Tyᴹ (Γᴹ ▷ᴹ Sumᶜ Aᴹ Bᴹ) j P)
    {l : Tm (Γ ▷ A) (P [ to-inl ]T)} {r : Tm (Γ ▷ B) (P [ to-inr ]T)} (lᴹ : Tmᴹ (Γᴹ ▷ᴹ Aᴹ) (Pᴹ [ onto-inl Aᴹ Bᴹ Pᴹ ]ᶜ) l) (rᴹ : Tmᴹ (Γᴹ ▷ᴹ Bᴹ) (Pᴹ [ onto-inr Aᴹ Bᴹ Pᴹ ]ᶜ) r) {σ : Sub Δ Γ} (σᴹ : Subᴹ Δᴹ Γᴹ σ) where
  Aᵈ = Aᴹ [ σᴹ ]ᶜ
  Bᵈ = Bᴹ [ σᴹ ]ᶜ
  Pᵈ = Pᴹ [ up (Sumᶜ Aᴹ Bᴹ) σᴹ refl ]ᶜ
  lᵈ = pulled {Aᴹ = Pᴹ [ onto-inl Aᴹ Bᴹ Pᴹ ]ᶜ} lᴹ (up Aᴹ σᴹ refl)
  rᵈ = pulled {Aᴹ = Pᴹ [ onto-inr Aᴹ Bᴹ Pᴹ ]ᶜ} rᴹ (up Bᴹ σᴹ refl)

  by-side-moved : ∀ {Ψ} {γ : Sub (cube Ψ) Δ} (x : Elem Δᴹ Ψ γ) {u} (v : Either (here Aᴹ (go σᴹ x)) (here Bᴹ (go σᴹ x)) u) → by-side Aᴹ Bᴹ Pᴹ lᴹ rᴹ (go σᴹ x) v ≡ by-side Aᵈ Bᵈ Pᵈ lᵈ rᵈ x v
  by-side-moved x (from-inl g) = refl
  by-side-moved x (from-inr g) = refl

  by-element-moved : ∀ {Ψ} {γ : Sub (cube Ψ) Δ} (x : Elem Δᴹ Ψ γ) {u} (g : Good (here (Sumᶜ Aᴹ Bᴹ) (go σᴹ x)) u) → by-element Aᴹ Bᴹ Pᴹ lᴹ rᴹ (go σᴹ x) g ≡ by-element Aᵈ Bᵈ Pᵈ lᵈ rᵈ x g
  by-element-moved {Ψ} x g = cong (result-along Aᴹ Bᴹ Pᴹ lᴹ rᴹ (go σᴹ x) (spread-val g)) (by-side-moved x (val g Ψ id))

sums : Sums
sums = record
  { Sumᴹ = Sumᶜ
  ; inlᴹ = λ {Aᴹ = Aᴹ} {Bᴹ} tᴹ e → retype {Aᴹ = Sumᶜ Aᴹ Bᴹ} e (inlᶜ {Aᴹ = Aᴹ} {Bᴹ} tᴹ)
  ; inrᴹ = λ {Aᴹ = Aᴹ} {Bᴹ} tᴹ e → retype {Aᴹ = Sumᶜ Aᴹ Bᴹ} e (inrᶜ {Aᴹ = Aᴹ} {Bᴹ} tᴹ)
  ; Sum[]ᴹ = refl
  ; inl[]ᴹ = λ { refl refl e'' → refl }
  ; inr[]ᴹ = λ { refl refl e'' → refl }
  ; casesᴹ = λ {Aᴹ = Aᴹ} {Bᴹ} Pᴹ v w lᴹ rᴹ uᴹ h d → retype {Aᴹ = Pᴹ [ one uᴹ refl ]ᶜ} d (casesᶜ Aᴹ Bᴹ Pᴹ lᴹ rᴹ uᴹ)
  ; cases[]ᴹ = λ { {Aᴹ = Aᴹ} {Bᴹ} {σᴹ = σᴹ} {Pᴹ} v w {lᴹ} {rᴹ} {uᴹ} h refl refl f v' w' a b m n k h' d' → tm-equal _ _ λ Ψ γ x → by-element-moved Aᴹ Bᴹ Pᴹ lᴹ rᴹ σᴹ x (values uᴹ (go σᴹ x)) }
  ; cases-inlᴹ = λ { v w e h refl a d' → refl }
  ; cases-inrᴹ = λ { v w e h refl a d' → refl }
  }
