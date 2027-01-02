import Cubes.Decisions

module Valued.LineRegions (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Cubes.Base Variables
open import Cubes.Contexts Variables
open Contexts contexts
open import Cubes.KanArrows Variables using (yo; yo-self; to-yo)
open import Cubes.Regions Variables
open import Valued.Contexts Variables
open import Valued.Cubes Variables
open import Valued.Regions Variables using (Regionᵛ; _[_]ᴿ; Everywhere; _▷Rᵛ_; everywhere-at; pRᵛ; in-region; inside?; here-inside; inside-moved; everywhere)
open import Valued.Points Variables decisions using (Elemᵛ; fromᵛ)

opaque
  unfolding inside? fromᵛ _,Iᵛ_ pRᵛ

  -- An element of a context, with a new place
  new-place : ∀ {Ψ γ} → Elemᵛ Γᵛ Ψ γ → Subᵛ (yoᵛ (Ψ +)) (Γᵛ ▷Iᵛ)
  new-place {Ψ = Ψ} {γ} x = (fromᵛ x ∘ᵛ onᵛ {yoᵛ (Ψ +)} {Ψ} pI) ,Iᵛ qI

  -- The elements with which every place of a line is inside
  alwaysᴿ : Regionᵛ (Γᵛ ▷Iᵛ) → Regionᵛ Γᵛ
  alwaysᴿ K = regionᶜ (λ Ψ γ x → inside? (K [ new-place x ]ᴿ)) λ Ψ γ x e Φ ρ → inside-moved {K = K [ new-place x ]ᴿ} e (ρ ↑I)

  always-moved : {K : Regionᵛ (Γᵛ ▷Iᵛ)} {σ : Subᵛ Δᵛ Γᵛ} → alwaysᴿ K [ σ ]ᴿ ≡ω alwaysᴿ (K [ σ ↑Iᵛ ]ᴿ)
  always-moved = refl

  always-everywhere : {K : Regionᵛ (Γᵛ ▷Iᵛ)} → Everywhere K → Everywhere (alwaysᴿ K)
  always-everywhere {K = K} e Ψ γ x = here-inside {K = K [ new-place x ]ᴿ} (everywhere-at {K = K} e (new-place x))

  every-place : {K : Regionᵛ (Γᵛ ▷Iᵛ)} → Everywhere (alwaysᴿ K) → Everywhere K
  every-place {Γᵛ = Γᵛ} {K = K} e Ψ γ x = same-inside (from-partsᵛ (fromᵛ x)) (inside-moved {K = K [ new-place (go (Whole-sub.val pIᵛ) x) ]ᴿ} (e Ψ (pI ∘ γ) (go (Whole-sub.val pIᵛ) x)) ⟨ qI [ γ ]I ⟩I)
    where
    same-inside : {σ δ : Subᵛ (yoᵛ Ψ) (Γᵛ ▷Iᵛ)} → σ ≡ω δ → inside? (K [ σ ]ᴿ) ≡ true → inside? (K [ δ ]ᴿ) ≡ true
    same-inside refl e = e
{-# REWRITE always-moved #-}

-- The line over the region where all of it is inside
always-inside : {K : Regionᵛ (Γᵛ ▷Iᵛ)} → Everywhere (K [ pRᵛ {K = alwaysᴿ K} ↑Iᵛ ]ᴿ)
always-inside {K = K} = every-place {K = K [ pRᵛ {K = alwaysᴿ K} ↑Iᵛ ]ᴿ} (in-region {K = alwaysᴿ K})
