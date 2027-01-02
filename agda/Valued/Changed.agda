import Cubes.Decisions

module Valued.Changed (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
import Terms.Along
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables
open import Valued.Along Variables decisions

-- What is composed after replacing the variables is given by any sides that agree with the old ones wherever they are looked at.
module _ {Γ Δ : Conᵛ} {i : Nat} (σ : Subᵛ Δ Γ) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) where
  private
    r' = r [ ⌊ σ ⌋ˢ ]I
    s' = s [ ⌊ σ ⌋ˢ ↑I ]I
    c' : s' ≡ r' [ pI ]I
    c' = cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c

  module _ (L : Kan (Γ ▷Iᵛ) i) (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (type-of L [ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (type-of L [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl)
      (u' : Tmᵛ (Δ ▷Iᵛ ▷Fᵛ s') (type-of L [ (σ ↑Iᵛ) ∘ᵛ pFᵛ {r = s'} ]ᵛᵀ)) (a' : Tmᵛ Δ (type-of L [ σ ,Iᵛ start ]ᵛᵀ)) (b' : a' [ pFᵛ {r = r'} ]ᵛ refl ≡ω u' [ sides-startᵛ {r = r'} {s'} c' ]ᵛ refl)
      (same : ∀ {Θ} (τ : Subᵛ Θ (Δ ▷Iᵛ)) (g : s' [ ⌊ τ ⌋ˢ ]I ≡ finish) → u [ _,Fᵛ_ {r = s} ((σ ↑Iᵛ) ∘ᵛ τ) g ]ᵛ refl ≡ω u' [ _,Fᵛ_ {r = s'} τ g ]ᵛ refl) (same-base : a [ σ ]ᵛ refl ≡ω a') where
    along-changed : Alongᵛ.composed L {r} {s} c u a b [ σ ]ᵛ refl ≡ω Alongᵛ.composed (L [ σ ↑Iᵛ ]ᴷᵛ) {r'} {s'} c' u' a' b'
    along-changed = transω (along-moved L {r} {s} c u a b σ) (with-same (same (pFᵛ {r = s'}) on-face) same-base (moved-terms (_↑Fᵛ {r = r} σ) b) b')
      where
      with-same : ∀ {v v' : Tmᵛ (Δ ▷Iᵛ ▷Fᵛ s') (type-of L [ (σ ↑Iᵛ) ∘ᵛ pFᵛ {r = s'} ]ᵛᵀ)} {d d' : Tmᵛ Δ (type-of L [ σ ,Iᵛ start ]ᵛᵀ)} → v ≡ω v' → d ≡ω d' → (e : d [ pFᵛ {r = r'} ]ᵛ refl ≡ω v [ sides-startᵛ {r = r'} {s'} c' ]ᵛ refl)
        (e' : d' [ pFᵛ {r = r'} ]ᵛ refl ≡ω v' [ sides-startᵛ {r = r'} {s'} c' ]ᵛ refl) → Alongᵛ.composed (L [ σ ↑Iᵛ ]ᴷᵛ) {r'} {s'} c' v d e ≡ω Alongᵛ.composed (L [ σ ↑Iᵛ ]ᴷᵛ) {r'} {s'} c' v' d' e'
      with-same refl refl e e' = refl

  module _ (A : Kan Γ i) (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (type-of A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (type-of A)) (b : Starts A {r} {s} c u a)
      (u' : Tmᵛ (Δ ▷Iᵛ ▷Fᵛ s') (type-of A [ σ ∘ᵛ pIᵛ ∘ᵛ pFᵛ {r = s'} ]ᵛᵀ)) (a' : Tmᵛ Δ (type-of A [ σ ]ᵛᵀ)) (b' : Starts (A [ σ ]ᴷᵛ) {r'} {s'} c' u' a')
      (same : ∀ {Θ} (τ : Subᵛ Θ (Δ ▷Iᵛ)) (g : s' [ ⌊ τ ⌋ˢ ]I ≡ finish) → u [ _,Fᵛ_ {r = s} ((σ ↑Iᵛ) ∘ᵛ τ) g ]ᵛ refl ≡ω u' [ _,Fᵛ_ {r = s'} τ g ]ᵛ refl) (same-base : a [ σ ]ᵛ refl ≡ω a') where
    comp-changed : compᵛ A {r} {s} c u a b refl [ σ ]ᵛ refl ≡ω compᵛ (A [ σ ]ᴷᵛ) {r'} {s'} c' u' a' b' refl
    comp-changed = with-same (same (pFᵛ {r = s'}) on-face) same-base (moved-terms (_↑Fᵛ {r = r} σ) b) b'
      where
      with-same : ∀ {v v' : Tmᵛ (Δ ▷Iᵛ ▷Fᵛ s') (type-of A [ σ ∘ᵛ pIᵛ ∘ᵛ pFᵛ {r = s'} ]ᵛᵀ)} {d d' : Tmᵛ Δ (type-of A [ σ ]ᵛᵀ)} → v ≡ω v' → d ≡ω d' → (e : Starts (A [ σ ]ᴷᵛ) {r'} {s'} c' v d) (e' : Starts (A [ σ ]ᴷᵛ) {r'} {s'} c' v' d') →
        compᵛ (A [ σ ]ᴷᵛ) {r'} {s'} c' v d e refl ≡ω compᵛ (A [ σ ]ᴷᵛ) {r'} {s'} c' v' d' e' refl
      with-same refl refl e e' = refl

-- Wherever the face is reached, what is composed is where the sides finish.
along-onᵛ : {Γ Δ : Conᵛ} (L : Kan (Γ ▷Iᵛ) i) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (type-of L [ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (type-of L [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl)
  (τ : Subᵛ Δ Γ) (f : r [ ⌊ τ ⌋ˢ ]I ≡ finish) (g : s [ ⌊ τ ⌋ˢ ,I finish ]I ≡ finish) → Alongᵛ.composed L {r} {s} c u a b [ τ ]ᵛ refl ≡ω u [ _,Fᵛ_ {r = s} (τ ,Iᵛ finish) g ]ᵛ refl
along-onᵛ L {r} {s} c u a b τ f g = transω (along-moved L {r} {s} c u a b τ)
  (Alongᵛ.composed-reached (L [ τ ↑Iᵛ ]ᴷᵛ) {r [ ⌊ τ ⌋ˢ ]I} {s [ ⌊ τ ⌋ˢ ↑I ]I} (cong (_[ ⌊ τ ⌋ˢ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (τ ↑Iᵛ) ]ᵛ refl) (a [ τ ]ᵛ refl) (moved-terms (_↑Fᵛ {r = r} τ) b) f)

comp-onᵛ : {Γ Δ : Conᵛ} (A : Kan Γ i) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (type-of A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (type-of A)) (b : Starts A {r} {s} c u a)
  (τ : Subᵛ Δ Γ) (f : r [ ⌊ τ ⌋ˢ ]I ≡ finish) (g : s [ ⌊ τ ⌋ˢ ,I finish ]I ≡ finish) → compᵛ A {r} {s} c u a b refl [ τ ]ᵛ refl ≡ω u [ _,Fᵛ_ {r = s} (τ ,Iᵛ finish) g ]ᵛ refl
comp-onᵛ A {r} {s} c u a b τ f g = comp-reachedᵛ {A = A [ τ ]ᴷᵛ} {r [ ⌊ τ ⌋ˢ ]I} {s [ ⌊ τ ⌋ˢ ↑I ]I} {cong (_[ ⌊ τ ⌋ˢ ↑I ]I) c} {u [ _↑Fᵛ {r = s} (τ ↑Iᵛ) ]ᵛ refl} {a [ τ ]ᵛ refl} {moved-terms (_↑Fᵛ {r = r} τ) b} f

-- Without the values, what is composed is given by any sides and base that are the old ones without their values.
syn-along-changed : {Γ : Conᵛ} (L : Kan (Γ ▷Iᵛ) i) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (type-of L [ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (type-of L [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl)
  {u' : Tm (⌊ Γ ⌋ ▷I ▷F s) (⌊ type-of L ⌋ᵀ [ pF ]T)} {a' : Tm ⌊ Γ ⌋ (⌊ type-of L ⌋ᵀ [ ⟨ start ⟩I ]T)} (b' : a' [ pF {r = r} ] refl ≡ u' [ sides-start c ] refl) → ⌊ u ⌋ᵗ ≡ u' → ⌊ a ⌋ᵗ ≡ a' →
  ⌊ Alongᵛ.composed L {r} {s} c u a b ⌋ᵗ ≡ Terms.Along.Along.composed ⌊ type-of L ⌋ᵀ {r} {s} c u' a' b'
syn-along-changed {Γ = Γ} L {r} {s} c u a b b' refl refl = syn-along {Δ = Γ} L {r} {s} c u a b

-- Sides and a base along a line that is equal to one type everywhere are sides and a base in that type.
module _ {Γ : Conᵛ} {i : Nat} (A : Kan Γ i) {L : Kan (Γ ▷Iᵛ) i} (e : L ≡ω A [ pIᵛ ]ᴷᵛ) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I)
    (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (type-of L [ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (type-of L [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) where
  sides-in : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (type-of A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)
  sides-in = u [ idᵛ ]ᵛ congω (λ (K : Kan (Γ ▷Iᵛ) i) → type-of K [ pFᵛ {r = s} ]ᵛᵀ) (symω e)

  base-in : Tmᵛ Γ (type-of A)
  base-in = a [ idᵛ ]ᵛ congω (λ (K : Kan (Γ ▷Iᵛ) i) → type-of K [ ⟨ start ⟩Iᵛ ]ᵛᵀ) (symω e)

starts-in : {Γ : Conᵛ} (A : Kan Γ i) {L : Kan (Γ ▷Iᵛ) i} (e : L ≡ω A [ pIᵛ ]ᴷᵛ) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (type-of L [ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (type-of L [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) →
  a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl → Starts A {r} {s} c (sides-in A e {r} {s} c u a) (base-in A e {r} {s} c u a)
starts-in A refl c u a b = b

-- Known only by its laws
opaque
  comp-inᵛ : {Γ : Conᵛ} (A : Kan Γ i) {L : Kan (Γ ▷Iᵛ) i} (e : L ≡ω A [ pIᵛ ]ᴷᵛ) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (type-of L [ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (type-of L [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) →
    a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl → Tmᵛ Γ (type-of A)
  comp-inᵛ A e {r} {s} c u a b = compᵛ A {r} {s} c (sides-in A e {r} {s} c u a) (base-in A e {r} {s} c u a) (starts-in A e {r} {s} c u a b) refl

  comp-in-onᵛ : {Γ Δ : Conᵛ} (A : Kan Γ i) {L : Kan (Γ ▷Iᵛ) i} (e : L ≡ω A [ pIᵛ ]ᴷᵛ) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (type-of L [ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (type-of L [ ⟨ start ⟩Iᵛ ]ᵛᵀ))
    (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) (τ : Subᵛ Δ Γ) (f : r [ ⌊ τ ⌋ˢ ]I ≡ finish) (g : s [ ⌊ τ ⌋ˢ ,I finish ]I ≡ finish) (d : type-of A [ τ ]ᵛᵀ ≡ω type-of L [ τ ,Iᵛ finish ]ᵛᵀ) →
    comp-inᵛ A {L} e {r} {s} c u a b [ τ ]ᵛ refl ≡ω u [ _,Fᵛ_ {r = s} (τ ,Iᵛ finish) g ]ᵛ d
  comp-in-onᵛ A refl {r} {s} c u a b τ f g d = comp-onᵛ A {r} {s} c u a b τ f g

-- The same after replacing the variables, and without the values
module _ {Γ Δ : Conᵛ} {i : Nat} (σ : Subᵛ Δ Γ) (A : Kan Γ i) {L : Kan (Γ ▷Iᵛ) i} (e : L ≡ω A [ pIᵛ ]ᴷᵛ) (e' : L [ σ ↑Iᵛ ]ᴷᵛ ≡ω A [ σ ∘ᵛ pIᵛ ]ᴷᵛ) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I)
    (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (type-of L [ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (type-of L [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl)
    (u' : Tmᵛ (Δ ▷Iᵛ ▷Fᵛ s [ ⌊ σ ⌋ˢ ↑I ]I) (type-of L [ (σ ↑Iᵛ) ∘ᵛ pFᵛ {r = s [ ⌊ σ ⌋ˢ ↑I ]I} ]ᵛᵀ)) (a' : Tmᵛ Δ (type-of L [ σ ,Iᵛ start ]ᵛᵀ))
    (b' : a' [ pFᵛ {r = r [ ⌊ σ ⌋ˢ ]I} ]ᵛ refl ≡ω u' [ sides-startᵛ {r = r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) ]ᵛ refl)
    (same : ∀ {Θ} (τ : Subᵛ Θ (Δ ▷Iᵛ)) (g : s [ (⌊ σ ⌋ˢ ↑I) ∘ ⌊ τ ⌋ˢ ]I ≡ finish) → u [ _,Fᵛ_ {r = s} ((σ ↑Iᵛ) ∘ᵛ τ) g ]ᵛ refl ≡ω u' [ _,Fᵛ_ {r = s [ ⌊ σ ⌋ˢ ↑I ]I} τ g ]ᵛ refl) (same-base : a [ σ ]ᵛ refl ≡ω a') where
  opaque
    unfolding comp-inᵛ

    comp-in-changed : comp-inᵛ A {L} e {r} {s} c u a b [ σ ]ᵛ refl ≡ω comp-inᵛ (A [ σ ]ᴷᵛ) {L [ σ ↑Iᵛ ]ᴷᵛ} e' {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) u' a' b'
    comp-in-changed = from-type e e' u a b u' a' b' same same-base
      where
      from-type : {L : Kan (Γ ▷Iᵛ) i} (e : L ≡ω A [ pIᵛ ]ᴷᵛ) (e' : L [ σ ↑Iᵛ ]ᴷᵛ ≡ω A [ σ ∘ᵛ pIᵛ ]ᴷᵛ)
        (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (type-of L [ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (type-of L [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl)
        (u' : Tmᵛ (Δ ▷Iᵛ ▷Fᵛ s [ ⌊ σ ⌋ˢ ↑I ]I) (type-of L [ (σ ↑Iᵛ) ∘ᵛ pFᵛ {r = s [ ⌊ σ ⌋ˢ ↑I ]I} ]ᵛᵀ)) (a' : Tmᵛ Δ (type-of L [ σ ,Iᵛ start ]ᵛᵀ))
        (b' : a' [ pFᵛ {r = r [ ⌊ σ ⌋ˢ ]I} ]ᵛ refl ≡ω u' [ sides-startᵛ {r = r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) ]ᵛ refl)
        (same : ∀ {Θ} (τ : Subᵛ Θ (Δ ▷Iᵛ)) (g : s [ (⌊ σ ⌋ˢ ↑I) ∘ ⌊ τ ⌋ˢ ]I ≡ finish) → u [ _,Fᵛ_ {r = s} ((σ ↑Iᵛ) ∘ᵛ τ) g ]ᵛ refl ≡ω u' [ _,Fᵛ_ {r = s [ ⌊ σ ⌋ˢ ↑I ]I} τ g ]ᵛ refl) (same-base : a [ σ ]ᵛ refl ≡ω a') →
        comp-inᵛ A {L} e {r} {s} c u a b [ σ ]ᵛ refl ≡ω comp-inᵛ (A [ σ ]ᴷᵛ) {L [ σ ↑Iᵛ ]ᴷᵛ} e' {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) u' a' b'
      from-type refl e' u a b u' a' b' same same-base = comp-changed σ {r} {s} c A u a b u' a' b' same same-base

opaque
  unfolding comp-inᵛ Terms.Along.comp-in

  syn-comp-in : {Γ : Conᵛ} (A : Kan Γ i) {L : Kan (Γ ▷Iᵛ) i} (e : L ≡ω A [ pIᵛ ]ᴷᵛ) (e' : ⌊ type-of L ⌋ᵀ ≡ ⌊ type-of A ⌋ᵀ [ pI ]T) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I)
    (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (type-of L [ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (type-of L [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl)
    {u' : Tm (⌊ Γ ⌋ ▷I ▷F s) (⌊ type-of L ⌋ᵀ [ pF ]T)} {a' : Tm ⌊ Γ ⌋ (⌊ type-of L ⌋ᵀ [ ⟨ start ⟩I ]T)} (b' : a' [ pF {r = r} ] refl ≡ u' [ sides-start c ] refl) → ⌊ u ⌋ᵗ ≡ u' → ⌊ a ⌋ᵗ ≡ a' →
    ⌊ comp-inᵛ A {L} e {r} {s} c u a b ⌋ᵗ ≡ Terms.Along.comp-in ⌊ type-of A ⌋ᵀ {⌊ type-of L ⌋ᵀ} e' {r} {s} c u' a' b'
  syn-comp-in A refl e' c u a b b' refl refl = refl
