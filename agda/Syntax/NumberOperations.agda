module Syntax.NumberOperations where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Numbers
open import Syntax.Kan

number-before : Tm Γ ℕ → Tm Γ ℕ
number-before n = rec ℕ (ze refl) (q refl [ p ] refl) n refl

su-same : {m n : Tm Γ ℕ} → su m refl ≡ su n refl → m ≡ n
su-same = cong number-before

-- The type of numbers does not depend on anything, so nothing happens along its lines.
-- A composition of numbers that all start in the same way starts in that way.
postulate
  transp-ℕ : (r : Int Γ) (c : Unchanging {Γ} ℕ r) (t : Tm Γ ℕ) {D : Ty Γ zero} (d : D ≡ ℕ) → transp {Γ} ℕ r c t d ≡ t [ id ] d
  comp-ze : {r : Int Γ} {s : Int (Γ ▷I)} {c : s ≡ r [ pI ]I} {x : ℕ ≡ ℕ} {y : ℕ ≡ ℕ} {b : ze {X = ℕ {Γ ▷F r}} refl ≡ ze refl} {X : Ty Γ zero} {e : X ≡ ℕ} →
    comp {A = ℕ} {r} {s} c (ze x) (ze y) b e ≡ ze e
  comp-su : {r : Int Γ} {s : Int (Γ ▷I)} {c : s ≡ r [ pI ]I} {u : Tm (Γ ▷I ▷F s) ℕ} {a : Tm Γ ℕ} {x : ℕ ≡ ℕ} {y : ℕ ≡ ℕ}
    {b : su (a [ pF {r = r} ] refl) refl ≡ su (u [ sides-start c ] refl) refl} {X : Ty Γ zero} {e : X ≡ ℕ} →
    comp {A = ℕ} {r} {s} c (su u x) (su a y) b e ≡ su (comp {A = ℕ} {r} {s} c u a (su-same b) refl) e
{-# REWRITE comp-ze comp-su #-}
