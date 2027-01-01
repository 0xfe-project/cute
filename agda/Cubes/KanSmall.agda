open import Cubes.Decisions

module Cubes.KanSmall (decisions : Decisions) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Small
open import Syntax.Kan
open import Syntax.SmallOperations
open import Cubes.Base
open import Cubes.Contexts
open Contexts contexts
open import Cubes.Small
open import Cubes.Faces
open Decisions decisions using (same-on-face)

only-equal : ∀ {Ψ t} (v w : Only Ψ t) → v ≡ w
only-equal only only = refl

is-unit : ∀ {Ψ t} → Only Ψ t → t ≡ unit refl
is-unit only = refl

units-join : {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) {u : Tm (Γ ▷I ▷F s) Unit} {a : Tm Γ Unit} (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl) → u ≡ unit refl → a ≡ unit refl →
  unit refl ≡ comp {A = Unit} {r} {s} c u a b refl
units-join c b refl refl = refl

module _ {Γᴹ : Conᴹ Γ} {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) where
  joined-unit : {a : Tm Γ Unit} {u : Tm (Γ ▷I ▷F s) Unit} (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl) → Tmᴹ (faceᶜ (Γᴹ ▷Iᴹ) s) Unitᶜ u → Tmᴹ Γᴹ Unitᶜ a → Tmᴹ Γᴹ Unitᶜ (comp {A = Unit} {r} {s} c u a b refl)
  joined-unit {u = u} b uᴹ aᴹ = tm (λ Ψ γ x → carry₀ (λ v _ → Only Ψ v) only (units-join {r = r [ γ ]I} {s [ γ ↑I ]I} (cong (_[ γ ↑I ]I) c) (cong (λ v → v [ γ ↑F ] refl) b) (sides-unit Ψ γ x) (is-unit (value aᴹ Ψ γ x))))
      (λ Ψ γ x Φ ρ → only-equal _ _)
    where
    sides-unit : ∀ Ψ γ → Elem Γᴹ Ψ γ → u [ γ ↑I ↑F ] refl ≡ unit refl
    sides-unit Ψ γ x = same-on-face (Ψ +) (s [ γ ↑I ]I) _ _ λ Φ δ g → is-unit (value uᴹ Φ ((γ ↑I ∘ δ) ,F g) (onto (wholeI (x ∣ (pI ∘ δ)) (qI [ δ ]I)) g))

  joined-empty : {a : Tm Γ Empty} {u : Tm (Γ ▷I ▷F s) Empty} (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl) → Tmᴹ Γᴹ Emptyᶜ a → Tmᴹ Γᴹ Emptyᶜ (comp {A = Empty} {r} {s} c u a b refl)
  joined-empty b aᴹ = tm (λ Ψ γ x → value aᴹ Ψ γ x) (λ Ψ γ x Φ ρ → never-equal (value aᴹ Ψ γ x))
