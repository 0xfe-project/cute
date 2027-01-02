module Terms.Extension where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Functions
open import Syntax.Pairs
open import Syntax.Paths
open import Terms.Equivalences
open import Terms.Between
open import Syntax.Kan
open import Terms.Ways
open import Terms.Nearest
open import Terms.Agreeing

-- Elements that are given on two faces, extended to the whole of a type that has one element
module Extend {Γ : Con} {i : Nat} (F : Ty Γ i) (s : Tm Γ (Single F)) (r o : Int Γ) (u : Tm (Γ ▷F r) (F [ pF ]T)) (v : Tm (Γ ▷F o) (F [ pF ]T))
    (w : Agreeing F r o u v) where

  u-way : Tm (Γ ▷F r ▷I) (F [ pF ∘ pI ]T)
  u-way = approach {F = F [ pF ]T} (s [ pF ] refl) u

  v-way : Tm (Γ ▷F o ▷I) (F [ pF ∘ pI ]T)
  v-way = approach {F = F [ pF ]T} (s [ pF ] refl) v

  approaches-meet : ∀ {Δ} (σ : Sub Δ Γ) (k : Int Δ) (a : r [ σ ]I ≡ finish) (b : o [ σ ]I ≡ finish) → u-way [ (σ ,F a) ,I k ] refl ≡ v-way [ (σ ,F b) ,I k ] refl
  approaches-meet σ k a b = trans (approach-place {F = F [ pF ]T} (s [ pF ] refl) u (σ ,F a) k)
    (trans (cong (λ (z : Tm _ (F [ σ ]T)) → approach-at {F = F [ σ ]T} (s [ σ ] refl) refl z k refl) {u [ σ ,F a ] refl} {v [ σ ,F b ] refl} (agree w σ a b)) (sym (approach-place {F = F [ pF ]T} (s [ pF ] refl) v (σ ,F b) k)))

  ways-meet : Meeting F r o u-way v-way (center {F = F} s refl refl)
  ways-meet = meeting (sym (approach-place {F = F [ pF ]T} (s [ pF ] refl) u id start)) (sym (approach-place {F = F [ pF ]T} (s [ pF ] refl) v id start)) approaches-meet

  opaque
    nearest : Tm Γ F
    nearest = compose F r o u-way v-way (center {F = F} s refl refl) ways-meet

    nearest-is : nearest ≡ compose F r o u-way v-way (center {F = F} s refl refl) ways-meet
    nearest-is = refl

    nearest-first : ∀ {Δ} (σ : Sub Δ Γ) (a : r [ σ ]I ≡ finish) → nearest [ σ ] refl ≡ u [ σ ,F a ] refl
    nearest-first σ a = trans (compose-first F r o u-way v-way (center {F = F} s refl refl) ways-meet σ a) (approach-place {F = F [ pF ]T} (s [ pF ] refl) u (σ ,F a) finish)

    nearest-second : ∀ {Δ} (σ : Sub Δ Γ) (b : o [ σ ]I ≡ finish) → nearest [ σ ] refl ≡ v [ σ ,F b ] refl
    nearest-second σ b = trans (compose-second F r o u-way v-way (center {F = F} s refl refl) ways-meet σ b) (approach-place {F = F [ pF ]T} (s [ pF ] refl) v (σ ,F b) finish)
