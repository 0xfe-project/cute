import Cubes.Decisions

module Valued.Carrying (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Terms.Equivalences
open import Terms.Carrying
open import Valued.Contexts Variables
open import Valued.Functions Variables
open import Valued.Moves Variables
open import Valued.Covering Variables decisions
open import Valued.Equivalences Variables decisions

plain-kind : {A B : Kan Γᵛ i} → A ≡ω B → ⌊ type-of A ⌋ᵀ ≡ ⌊ type-of B ⌋ᵀ
plain-kind refl = refl

opaque
  unfolding along-map

  along-mapᵛ : (L : Kan (Γᵛ ▷Iᵛ) i) {B : Kan Γᵛ i} → B ≡ω L [ ⟨ finish ⟩Iᵛ ]ᴷᵛ → {C : Tyᵛ Γᵛ i} → C ≡ω Arrowᵛ (type-of L [ ⟨ start ⟩Iᵛ ]ᵛᵀ) (type-of B) → Tmᵛ Γᵛ C
  along-mapᵛ L b e = lamᵛ (transpᵛ (L [ pᵛ {A = type-of L [ ⟨ start ⟩Iᵛ ]ᵛᵀ} ↑Iᵛ ]ᴷᵛ) start (unchanging-nowhereᵛ {A = L [ pᵛ ↑Iᵛ ]ᴷᵛ}) (qᵛ refl) (congω (λ X → type-of X [ pᵛ {A = type-of L [ ⟨ start ⟩Iᵛ ]ᵛᵀ} ]ᵛᵀ) b)) e

  syn-along-map : {L : Kan (Γᵛ ▷Iᵛ) i} {B : Kan Γᵛ i} {b : B ≡ω L [ ⟨ finish ⟩Iᵛ ]ᴷᵛ} {C : Tyᵛ Γᵛ i} {e : C ≡ω Arrowᵛ (type-of L [ ⟨ start ⟩Iᵛ ]ᵛᵀ) (type-of B)} →
    ⌊ along-mapᵛ L {B} b {C} e ⌋ᵗ ≡ along-map ⌊ type-of L ⌋ᵀ {⌊ type-of B ⌋ᵀ} (plain-kind b) (same-types e)
  syn-along-map = refl

  along-mapᵛ[] : {L : Kan (Γᵛ ▷Iᵛ) i} {B : Kan Γᵛ i} {b : B ≡ω L [ ⟨ finish ⟩Iᵛ ]ᴷᵛ} {C : Tyᵛ Γᵛ i} {e : C ≡ω Arrowᵛ (type-of L [ ⟨ start ⟩Iᵛ ]ᵛᵀ) (type-of B)} {σ : Subᵛ Δᵛ Γᵛ} {X : Tyᵛ Δᵛ i} {e' : X ≡ω C [ σ ]ᵛᵀ} →
    along-mapᵛ L {B} b {C} e [ σ ]ᵛ e' ≡ω along-mapᵛ (L [ σ ↑Iᵛ ]ᴷᵛ) {B [ σ ]ᴷᵛ} (congω (_[ σ ]ᴷᵛ) b) {X} (transω e' (congω (_[ σ ]ᵛᵀ) e))
  along-mapᵛ[] = refl

  call-alongᵛ : (L : Kan (Γᵛ ▷Iᵛ) i) {B : Kan Γᵛ i} (b : B ≡ω L [ ⟨ finish ⟩Iᵛ ]ᴷᵛ) (x : Tmᵛ Γᵛ (type-of L [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) →
    callᵛ {T = type-of L [ ⟨ start ⟩Iᵛ ]ᵛᵀ} {type-of B} (along-mapᵛ L b refl) x ≡ω transpᵛ L start (unchanging-nowhereᵛ {A = L}) x (congω type-of b)
  call-alongᵛ L b x = refl
{-# REWRITE syn-along-map along-mapᵛ[] #-}
