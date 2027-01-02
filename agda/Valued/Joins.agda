module Valued.Joins (Variables : Prop) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Model.Sorts using (Σω; _,_; fst; snd; fstω)
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Model.Lifting sorts substitutions contexts
open import Cubes.Faces Variables
open import Cubes.Kan Variables
open import Cubes.KanTypes Variables
open import Cubes.KanJoin Variables
open import Cubes.KanReached Variables
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables

sides-startᵛ : {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} → s ≡ r [ pI ]I → Subᵛ (Γᵛ ▷Fᵛ r) (Γᵛ ▷Iᵛ ▷Fᵛ s)
sides-startᵛ {r = r} {s} c = _,Fᵛ_ {r = s} (pFᵛ {r = r} ,Iᵛ start) (trans (cong (_[ pF ,I start ]I) c) on-face)

sides-finishᵛ : {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} → s ≡ r [ pI ]I → r ≡ finish → Subᵛ Γᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s)
sides-finishᵛ {s = s} c f = _,Fᵛ_ {r = s} ⟨ finish ⟩Iᵛ (trans (cong (_[ ⟨ finish ⟩I ]I) c) f)

join-same : {Γᴹ : Conᴹ Γ} {A : Ty Γ i} (Aᴷ : Tyᴷ Γᴹ i A) {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) {u : Tm (Γ ▷I ▷F s) (A [ pI ∘ pF ]T)} {a : Tm Γ A}
  (uᴹ : Tmᴹ (faceᶜ (Γᴹ ▷Iᴹ) s) (raw Aᴷ [ pIᴹ ∘ᴹ outᶜ {r = s} ]ᶜ) u) (aᴹ : Tmᴹ Γᴹ (raw Aᴷ) a) (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl)
  (bᴹ : _≡ω_ {A = Σω (Tm (Γ ▷F r) (A [ pF ]T)) (Tmᴹ (faceᶜ Γᴹ r) (raw Aᴷ [ outᶜ {r = r} ]ᶜ))} (_ , pulled {Aᴹ = raw Aᴷ} aᴹ (outᶜ {r = r})) (_ , pulled {Aᴹ = raw Aᴷ [ pIᴹ ∘ᴹ outᶜ {r = s} ]ᶜ} uᴹ (startsᶜ Aᴷ c)))
  (f : r ≡ finish) (g : s [ ⟨ finish ⟩I ]I ≡ finish) → _≡ω_ {A = Σω (Tm Γ A) (Tmᴹ Γᴹ (raw Aᴷ))} (_ , joinᶜ Aᴷ c uᴹ aᴹ b bᴹ) (_ , pulled {Aᴹ = raw Aᴷ [ pIᴹ ∘ᴹ outᶜ {r = s} ]ᶜ} uᴹ (intoᶜ {r = s} (oneI finishᴹ) g))
join-same {A = A} Aᴷ {r} {s} c {u} {a} uᴹ aᴹ b bᴹ f g = tm-same {Aᴹ = raw Aᴷ} _ _ (comp-reached {A = A} {r} {s} {c} {u} {a} {b} f) λ Ψ γ x →
  valued-same {X = kind-at (raw Aᴷ) x} (comp-reached {A = A [ γ ]T} {r [ γ ]I} {s [ γ ↑I ]I} {cong (_[ γ ↑I ]I) c} {u [ γ ↑I ↑F ] refl} {a [ γ ] refl} {cong (λ v → v [ γ ↑F ] refl) b} (cong (_[ γ ]I) f))
    (join-reached (moves Aᴷ Ψ γ x) Ψ id (problem Aᴷ c uᴹ aᴹ b bᴹ x) (cong (_[ γ ]I) f))

tm-parts : {Γ : Whole-con} {A : Whole-ty Γ i} {X Y : Whole-tm Γ A} → X ≡ω Y → _≡ω_ {A = Σω (Tm (Whole-con.syn Γ) (Whole-ty.syn A)) (Tmᴹ (Whole-con.val Γ) (Whole-ty.val A))} (_ , Whole-tm.val X) (_ , Whole-tm.val Y)
tm-parts refl = refl

same-terms : {A : Tyᵛ Γᵛ i} {t u : Tmᵛ Γᵛ A} → t ≡ω u → ⌊ t ⌋ᵗ ≡ ⌊ u ⌋ᵗ
same-terms refl = refl

moved-terms : {A : Tyᵛ Γᵛ i} {t u : Tmᵛ Γᵛ A} (σ : Subᵛ Δᵛ Γᵛ) → t ≡ω u → t [ σ ]ᵛ refl ≡ω u [ σ ]ᵛ refl
moved-terms σ refl = refl

Starts : (A : Kan Γᵛ i) {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) → Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) (type-of A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ) → Tmᵛ Γᵛ (type-of A) → Prop
Starts A {r} {s} c u a = a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl

opaque
  unfolding transpᵛ

  compᵛ : (A : Kan Γᵛ i) {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) (type-of A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γᵛ (type-of A)) →
    Starts A {r} {s} c u a → {X : Tyᵛ Γᵛ i} → X ≡ω type-of A → Tmᵛ Γᵛ X
  compᵛ A {r} {s} c u a b {X} e = both (comp {A = Whole-kan.syn A} {r} {s} c (Whole-tm.syn u) (Whole-tm.syn a) (same-terms b) (same-types e))
    (retype {Aᴹ = raw (Whole-kan.val A)} {Whole-ty.val X} (is-type e) (joinᶜ (Whole-kan.val A) {r} {s} c (Whole-tm.val u) (Whole-tm.val a) (same-terms b) (tm-parts b)))

  syn-comp : {A : Kan Γᵛ i} {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} {c : s ≡ r [ pI ]I} {u : Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) (type-of A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)} {a : Tmᵛ Γᵛ (type-of A)}
    {b : Starts A {r} {s} c u a} {X : Tyᵛ Γᵛ i} {e : X ≡ω type-of A} →
    ⌊ compᵛ A {r} {s} c u a b e ⌋ᵗ ≡ comp {A = ⌊ type-of A ⌋ᵀ} {r} {s} c ⌊ u ⌋ᵗ ⌊ a ⌋ᵗ (same-terms b) (same-types e)
  syn-comp = refl
  comp[]ᵛ : {A : Kan Γᵛ i} {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} {c : s ≡ r [ pI ]I} {u : Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) (type-of A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)} {a : Tmᵛ Γᵛ (type-of A)}
    {b : Starts A {r} {s} c u a} {X : Tyᵛ Γᵛ i} {e : X ≡ω type-of A} {σ : Subᵛ Δᵛ Γᵛ} {Y : Tyᵛ Δᵛ i} {e' : Y ≡ω X [ σ ]ᵛᵀ} →
    compᵛ A {r} {s} c u a b e [ σ ]ᵛ e' ≡ω compᵛ (A [ σ ]ᴷᵛ) {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (a [ σ ]ᵛ refl)
      (moved-terms (_↑Fᵛ {r = r} σ) b) (type-at σ e' e)
  comp[]ᵛ {e = refl} {e' = refl} = refl
  -- Where the face is reached, a composition is where the sides finish.
  comp-reachedᵛ : {A : Kan Γᵛ i} {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} {c : s ≡ r [ pI ]I} {u : Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) (type-of A [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)} {a : Tmᵛ Γᵛ (type-of A)}
    {b : Starts A {r} {s} c u a} {X : Tyᵛ Γᵛ i} {e : X ≡ω type-of A} (f : r ≡ finish) →
    compᵛ A {r} {s} c u a b e ≡ω u [ sides-finishᵛ {r = r} {s} c f ]ᵛ e
  comp-reachedᵛ {A = A} {r} {s} {c} {u} {a} {b} {e = refl} f = whole-tm (join-same (Whole-kan.val A) {r} {s} c (Whole-tm.val u) (Whole-tm.val a) (same-terms b) (tm-parts b) f (trans (cong (_[ ⟨ finish ⟩I ]I) c) f))
{-# REWRITE syn-comp comp[]ᵛ #-}
