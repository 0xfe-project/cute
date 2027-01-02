module Moving.Elements (Variables : Prop) where

open import Equality
open import Syntax
open import Cubes Variables using (cube-model)
open import Cubes.Base Variables
open import Cubes.Contexts Variables using (tt; whole; _,_)
open import Cubes.Regions Variables using (nowhere)
open import Cubes.Kan Variables using (Part; part; complete)
open import Cubes.KanTypes Variables using (moves; raw)
open import Induction
open Hold cube-model using (every-con; every-ty)

-- A term about which nothing is known
nothing-known : ∀ {Ψ} {A : Ty (cube Ψ) i} {L : Local Ψ i A} {t : Tm (cube Ψ) A} → Part L t
nothing-known = part nowhere (λ _ _ ()) (λ _ _ ())

-- Every replacement of places and variables is an element of the context. A variable gets the value of a term about which nothing is known.
places : ∀ Ψ {Φ} (ρ : Φ ⇒ Ψ) → Elem (every-con (cube Ψ)) Φ ρ
places ∙ ρ = elem (λ _ _ → tt) (λ _ _ _ _ → refl)
places (Ψ +) ρ = elem (λ _ ρ' → places Ψ (pI ∘ ρ) ∣ ρ') (λ _ _ _ _ → refl)
places (Ψ & A [ v ]) {Φ} ρ = whole {Aᴹ = raw (every-ty A)} (before , spread (here (raw (every-ty A)) before) (complete (moves (every-ty A) Φ (p ∘ ρ) before) v Φ id (q refl [ ρ ] refl) nothing-known))
  where
  before : Elem (every-con (cube Ψ)) Φ (p ∘ ρ)
  before = places Ψ (p ∘ ρ)
