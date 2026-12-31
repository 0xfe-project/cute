module Syntax.Compositions where

open import Equality
open import Syntax.Contexts
open import Syntax.Faces
open import Syntax.Numbers

number-before : Tm Γ ℕ → Tm Γ ℕ
number-before n = rec ℕ (ze refl) (q refl [ p ] refl) n refl

su-same : {m n : Tm Γ ℕ} → su m refl ≡ su n refl → m ≡ n
su-same = cong number-before

-- Compositions of numbers. The sides are lines of numbers that are given on a face r and start at the base.
-- The result is where the sides finish, wherever the face is reached.
postulate
  hcomp : {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Γ ▷I ▷F s) ℕ) (a : Tm Γ ℕ) →
    a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl → X ≡ ℕ → Tm Γ X
  hcomp[] : {r : Int Γ} {s : Int (Γ ▷I)} {c : s ≡ r [ pI ]I} {u : Tm (Γ ▷I ▷F s) ℕ} {a : Tm Γ ℕ} {b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl}
    {X : Ty Γ zero} {Y : Ty Δ zero} {e : X ≡ ℕ} {σ : Sub Δ Γ} {e' : Y ≡ X [ σ ]T} →
    hcomp {r = r} {s} c u a b e [ σ ] e' ≡
      hcomp {r = r [ σ ]I} {s [ σ ↑I ]I} (cong (_[ σ ↑I ]I) c) (u [ σ ↑I ↑F ] refl) (a [ σ ] refl) (cong (λ v → v [ σ ↑F ] refl) b)
        (trans e' (cong (_[ σ ]T) e))
{-# REWRITE hcomp[] #-}
postulate
  hcomp-ze : {r : Int Γ} {s : Int (Γ ▷I)} {c : s ≡ r [ pI ]I} {x : ℕ ≡ ℕ} {y : ℕ ≡ ℕ} {b : ze {X = ℕ {Γ ▷F r}} refl ≡ ze refl} {X : Ty Γ zero} {e : X ≡ ℕ} →
    hcomp {r = r} {s} c (ze x) (ze y) b e ≡ ze e
  hcomp-su : {r : Int Γ} {s : Int (Γ ▷I)} {c : s ≡ r [ pI ]I} {u : Tm (Γ ▷I ▷F s) ℕ} {a : Tm Γ ℕ} {x : ℕ ≡ ℕ} {y : ℕ ≡ ℕ}
    {b : su (a [ pF {r = r} ] refl) refl ≡ su (u [ sides-start c ] refl) refl} {X : Ty Γ zero} {e : X ≡ ℕ} →
    hcomp {r = r} {s} c (su u x) (su a y) b e ≡ su (hcomp {r = r} {s} c u a (su-same b) refl) e
  hcomp-reached : {r : Int Γ} {s : Int (Γ ▷I)} {c : s ≡ r [ pI ]I} {u : Tm (Γ ▷I ▷F s) ℕ} {a : Tm Γ ℕ} {b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl}
    {X : Ty Γ zero} {e : X ≡ ℕ} (f : r ≡ finish) → hcomp {r = r} {s} c u a b e ≡ u [ sides-finish c f ] e

hcomp-finish : {s : Int (Γ ▷I)} {c : s ≡ finish} {u : Tm (Γ ▷I ▷F s) ℕ} {a : Tm Γ ℕ} {b : a [ pF {r = finish} ] refl ≡ u [ sides-start c ] refl}
  {X : Ty Γ zero} {e : X ≡ ℕ} → hcomp {r = finish} {s} c u a b e ≡ u [ sides-finish c refl ] e
hcomp-finish = hcomp-reached refl
{-# REWRITE hcomp-ze hcomp-su hcomp-finish #-}
