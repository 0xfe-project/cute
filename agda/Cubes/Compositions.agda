module Cubes.Compositions where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Numbers
open import Syntax.Compositions
open import Model.Sorts using (Σω; fst; snd; _,_; fstω)
open import Decided using (same-on-face)
open import Cubes.Base
open import Cubes.Contexts
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Cubes.Points using (wholeI)
open import Cubes.Recursion
open import Cubes.Numbers
open import Cubes.Faces
open import Model.Compositions sorts substitutions contexts places faces numbers

-- A number on a line is the same at every place of the line, and so is its value.
module _ {Ψ : Cube} where
  same-number : {t : Tm (cube (Ψ +)) ℕ} → Number (Ψ +) t → (i j : Int (cube Ψ)) → t [ ⟨ i ⟩I ] refl ≡ t [ ⟨ j ⟩I ] refl
  same-number ze-number i j = refl
  same-number (su-number n) i j = cong (λ t → su t refl) (same-number n i j)

  carried-su : {m n : Tm (cube Ψ) ℕ} (mᴹ : Number Ψ m) (e : m ≡ n) →
    carry₀ (λ v _ → Number Ψ v) (su-number mᴹ) (cong (λ t → su t refl) e) ≡ su-number (carry₀ (λ v _ → Number Ψ v) mᴹ e)
  carried-su mᴹ refl = refl

  same-value-on-line : {t : Tm (cube (Ψ +)) ℕ} (n : Number (Ψ +) t) (i j : Int (cube Ψ)) →
    carry₀ (λ v _ → Number Ψ v) (number-shift n Ψ ⟨ i ⟩I) (same-number n i j) ≡ number-shift n Ψ ⟨ j ⟩I
  same-value-on-line ze-number i j = refl
  same-value-on-line (su-number n) i j = trans (carried-su (number-shift n Ψ ⟨ i ⟩I) (same-number n i j)) (cong su-number (same-value-on-line n i j))

carried-twice : ∀ {Ψ} {l m n : Tm (cube Ψ) ℕ} (v : Number Ψ l) (e : l ≡ m) (e' : m ≡ n) →
  carry₀ (λ v _ → Number Ψ v) (carry₀ (λ v _ → Number Ψ v) v e) e' ≡ carry₀ (λ v _ → Number Ψ v) v (trans e e')
carried-twice v refl refl = refl

other-sides : {r : Int Γ} {s : Int (Γ ▷I)} {c : s ≡ r [ pI ]I} {u u' : Tm (Γ ▷I ▷F s) ℕ} {a : Tm Γ ℕ}
  {b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl} {b' : a [ pF {r = r} ] refl ≡ u' [ sides-start c ] refl} → u ≡ u' →
  hcomp {X = ℕ} c u a b refl ≡ hcomp c u' a b' refl
other-sides refl = refl

-- If the sides stay at the base, so does the composition.
stays : ∀ {Ψ} {r : Int (cube Ψ)} {s : Int (cube Ψ ▷I)} (c : s ≡ r [ pI ]I) {a : Tm (cube Ψ) ℕ} → Number Ψ a →
  hcomp {r = r} {s} c (a [ pI ∘ pF ] refl) a refl refl ≡ a
stays c ze-number = refl
stays {r = r} c (su-number n) = cong (λ t → su t refl) (stays {r = r} c n)

module Sides {Γ : Con} {Γᴹ : Conᴹ Γ} {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) {u : Tm (Γ ▷I ▷F s) ℕ} {a : Tm Γ ℕ}
  (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl) (uᴹ : Tmᴹ (faceᶜ (Γᴹ ▷Iᴹ) s) ℕᶜ u) (aᴹ : Tmᴹ Γᴹ ℕᶜ a) where

  reached : ∀ {Δ} (γ : Sub Δ Γ) → r [ γ ]I ≡ finish → (i : Int Δ) → s [ γ ,I i ]I ≡ finish
  reached γ f i = trans (cong (_[ γ ,I i ]I) c) f

  side : ∀ {Δ} (γ : Sub Δ Γ) → r [ γ ]I ≡ finish → Int Δ → Tm Δ ℕ
  side γ f i = u [ (γ ,I i) ,F reached γ f i ] refl

  side-value : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) (f : r [ γ ]I ≡ finish) (i : Int (cube Ψ)) → Number Ψ (side γ f i)
  side-value Ψ γ x f i = value uᴹ Ψ ((γ ,I i) ,F reached γ f i) (onto (wholeI x i) (reached γ f i))

  whole-side : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) (f : r [ γ ]I ≡ finish) → Number (Ψ +) (side (γ ∘ pI) (cong (_[ pI ]I) f) qI)
  whole-side Ψ γ x f = side-value (Ψ +) (γ ∘ pI) (x ∣ pI) (cong (_[ pI ]I) f) qI

  -- The sides stay at the base over every cube.
  side-is-base : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) (f : r [ γ ]I ≡ finish) (i : Int (cube Ψ)) → side γ f i ≡ a [ γ ] refl
  side-is-base Ψ γ x f i = trans (same-number (whole-side Ψ γ x f) i start) (sym (cong (λ v → v [ γ ,F f ] refl) b))

  sides-are-base : ∀ Ψ γ → Elem Γᴹ Ψ γ → u [ γ ↑I ↑F ] refl ≡ a [ γ ∘ pI ∘ pF ] refl
  sides-are-base Ψ γ x = same-on-face (Ψ +) (s [ γ ↑I ]I) _ _ λ Φ δ g →
    side-is-base Φ (γ ∘ pI ∘ δ) (x ∣ (pI ∘ δ)) (trans (sym (cong (_[ γ ↑I ∘ δ ]I) c)) g) (qI [ δ ]I)

  composed : Tm Γ ℕ
  composed = hcomp {r = r} {s} c u a b refl

  base-is-composed : ∀ Ψ γ → Elem Γᴹ Ψ γ → a [ γ ] refl ≡ composed [ γ ] refl
  base-is-composed Ψ γ x = sym (trans (other-sides {r = r [ γ ]I} {s [ γ ↑I ]I} {cong (_[ γ ↑I ]I) c} (sides-are-base Ψ γ x))
    (stays {r = r [ γ ]I} (cong (_[ γ ↑I ]I) c) (value aᴹ Ψ γ x)))

  composedᶜ : Tmᴹ Γᴹ ℕᶜ composed
  value composedᶜ Ψ γ x = carry₀ (λ v _ → Number Ψ v) (value aᴹ Ψ γ x) (base-is-composed Ψ γ x)
  value-shift composedᶜ Ψ γ x Φ ρ = trans (carried-shift (ℕᶜ {Γᴹ = Γᴹ}) Ψ γ x (value aᴹ Ψ γ x) (base-is-composed Ψ γ x) Φ ρ)
    (cong (λ v → carry₀ (λ v _ → Number Φ v) v (base-is-composed Φ (γ ∘ ρ) (x ∣ ρ))) (value-shift aᴹ Ψ γ x Φ ρ))

  side-values : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) (f : r [ γ ]I ≡ finish) (i j : Int (cube Ψ)) →
    carry₀ (λ v _ → Number Ψ v) (side-value Ψ γ x f i) (same-number (whole-side Ψ γ x f) i j) ≡ side-value Ψ γ x f j
  side-values Ψ γ x f i j = trans (cong (λ v → carry₀ (λ v _ → Number Ψ v) v (same-number (whole-side Ψ γ x f) i j)) (sym (at-place i)))
      (trans (same-value-on-line (whole-side Ψ γ x f) i j) (at-place j))
    where
    at-place : (i : Int (cube Ψ)) → number-shift (whole-side Ψ γ x f) Ψ ⟨ i ⟩I ≡ side-value Ψ γ x f i
    at-place i = value-shift uᴹ (Ψ +) _ (onto (wholeI (x ∣ pI) qI) (reached (γ ∘ pI) (cong (_[ pI ]I) f) qI)) Ψ ⟨ i ⟩I

  module _ (meet : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) (f : r [ γ ]I ≡ finish) →
      carry₀ (λ v _ → Number Ψ v) (value aᴹ Ψ γ x) (cong (λ v → v [ γ ,F f ] refl) b) ≡ side-value Ψ γ x f start) where

    composed-reached : ∀ Ψ γ (x : Elem Γᴹ Ψ γ) (f : r ≡ finish) →
      carry₀ (λ v _ → Number Ψ v) (value composedᶜ Ψ γ x) (cong (λ (v : Tm Γ ℕ) → v [ γ ] refl) (hcomp-reached {r = r} {s} {c} {u} {a} {b} {ℕ} {refl} f)) ≡
        side-value Ψ γ x (cong (_[ γ ]I) f) finish
    composed-reached Ψ γ x f = trans (carried-twice (value aᴹ Ψ γ x) (base-is-composed Ψ γ x) _)
      (trans (sym (carried-twice (value aᴹ Ψ γ x) (cong (λ v → v [ γ ,F g ] refl) b) (same-number (whole-side Ψ γ x g) start finish)))
      (trans (cong (λ v → carry₀ (λ v _ → Number Ψ v) v (same-number (whole-side Ψ γ x g) start finish)) (meet Ψ γ x g))
        (side-values Ψ γ x g start finish)))
      where
      g : r [ γ ]I ≡ finish
      g = cong (_[ γ ]I) f

-- The base and the sides have the same value where they meet.
values-start : {Γᴹ : Conᴹ Γ} {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) {u : Tm (Γ ▷I ▷F s) ℕ} {a : Tm Γ ℕ}
  {uᴹ : Tmᴹ (faceᶜ (Γᴹ ▷Iᴹ) s) ℕᶜ u} {aᴹ : Tmᴹ Γᴹ ℕᶜ a} {k : Starts {Γᴹ = Γᴹ} {r} {s} int int} → ∀ {m n} (b : Meets {Γᴹ = Γᴹ} {r} {s} int int c uᴹ aᴹ k m n) →
  ∀ Ψ γ (x : Elem Γᴹ Ψ γ) (f : r [ γ ]I ≡ finish) →
  carry₀ (λ v _ → Number Ψ v) (value aᴹ Ψ γ x) (cong (λ v → v [ γ ,F f ] refl) (fstω b)) ≡ Sides.side-value c (fstω b) uᴹ aᴹ Ψ γ x f start
values-start c b Ψ γ x f = value-of-same {Aᴹ = ℕᶜ} b Ψ (γ ,F f) (onto x f) (cong (λ v → v [ γ ,F f ] refl) (fstω b)) refl

compositions : Compositions
compositions = record
  { hcompᴹ = λ c uᴹ aᴹ k m n b e → retype {Aᴹ = ℕᶜ} e (Sides.composedᶜ (fstω c) (fstω b) uᴹ aᴹ)
  ; hcomp[]ᴹ = λ { c uᴹ aᴹ k m n b refl refl c' l v w k' m' n' b' e'' → refl }
  ; hcomp-zeᴹ = λ { c x y k m n b refl → refl }
  ; hcomp-suᴹ = λ { c uᴹ aᴹ x y k m n b b' refl → tm-equal _ _ λ Ψ γ x → carried-su (value aᴹ Ψ γ x) (Sides.base-is-composed (fstω c) (fstω b') uᴹ aᴹ Ψ γ x) }
  ; hcomp-reachedᴹ = λ { {r = r} {s} {u} {a} c uᴹ aᴹ k m n b refl f l e' → same-term {Aᴹ = ℕᶜ} (hcomp-reached {r = r} {s} {fstω c} {u} {a} {fstω b} {ℕ} {refl} (fstω f))
      λ Ψ γ x → Sides.composed-reached (fstω c) (fstω b) uᴹ aᴹ (values-start (fstω c) {uᴹ = uᴹ} {aᴹ} {k} {m} {n} b) Ψ γ x (fstω f) }
  }
