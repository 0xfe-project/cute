module Built.EqualParts where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Functions
open import Syntax.Pairs
open import Syntax.Paths
open import Syntax.Universes
open import Syntax.Marked
open import Cubes.Forms using (Form; functions; pairs; paths; raised; marked; universe)
open import Cubes.Decisions using (⊥ᵖ)

-- Here the contexts of the model may have variables.
record Allowed : Prop where

open import Cubes.Cube Allowed
open import Built Allowed
open import Decided Allowed using (decisions)
open import Cubes.Decisions Allowed using (Decisions)

-- A context with places and variables, but without faces
data Faceless : Con → Prop where
  no-variables : Faceless ◇
  place : Faceless Γ → Faceless (Γ ▷I)
  variable-of : Faceless Γ → (A : Ty Γ i) → Faceless (Γ ▷ A)

data Described : Con → Prop where
  described-by : (Ψ : Cube) → Described (cube Ψ)

describe : Faceless Γ → Described Γ
describe no-variables = described-by ∙
describe (place f) with describe f
... | described-by Ψ = described-by (Ψ +)
describe (variable-of f A) with describe f
... | described-by Ψ = described-by (Ψ & A [ record {} ])

-- In such a context, types that are equal have equal parts.
equal-functions : Faceless Γ → {A A' : Ty Γ i} {B : Ty (Γ ▷ A) i} {B' : Ty (Γ ▷ A') i} → Π A B ≡ Π A' B' → functions A B ≡ functions A' B'
equal-functions f with describe f
... | described-by Ψ = same-functions

equal-pairs : Faceless Γ → {A A' : Ty Γ i} {B : Ty (Γ ▷ A) i} {B' : Ty (Γ ▷ A') i} → Σ A B ≡ Σ A' B' → pairs A B ≡ pairs A' B'
equal-pairs f with describe f
... | described-by Ψ = same-pairs

equal-paths : Faceless Γ → {A A' : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} {s' : Tm Γ (A' [ ⟨ start ⟩I ]T)} {e' : Tm Γ (A' [ ⟨ finish ⟩I ]T)} →
  Path A s e ≡ Path A' s' e' → paths A s e ≡ paths A' s' e'
equal-paths f with describe f
... | described-by Ψ = same-paths

equal-raised : Faceless Γ → {A A' : Ty Γ i} → Up A ≡ Up A' → _≡_ {A = Form Γ (suc i)} (raised A) (raised A')
equal-raised f with describe f
... | described-by Ψ = same-raised

equal-marked : Faceless Γ → ∀ {m m'} {A A' : Ty Γ i} → Marked m A ≡ Marked m' A' → marked m A ≡ marked m' A'
equal-marked f with describe f
... | described-by Ψ = same-marked

-- A universe is never a type of functions, pairs or paths.
universe-not-functions : Faceless Γ → {A : Ty Γ (suc i)} {B : Ty (Γ ▷ A) (suc i)} → U i ≡ Π A B → ⊥ᵖ Allowed
universe-not-functions f with describe f
... | described-by Ψ = universe-no-functions

universe-not-pairs : Faceless Γ → {A : Ty Γ (suc i)} {B : Ty (Γ ▷ A) (suc i)} → U i ≡ Σ A B → ⊥ᵖ Allowed
universe-not-pairs f with describe f
... | described-by Ψ = universe-no-pairs

universe-not-paths : Faceless Γ → {A : Ty (Γ ▷I) (suc i)} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} → U i ≡ Path A s e → ⊥ᵖ Allowed
universe-not-paths f with describe f
... | described-by Ψ = universe-no-paths

-- The two ends of a line are different.
ends-apart : Faceless Γ → start {Γ} ≡ finish → ⊥ᵖ Allowed
ends-apart f with describe f
... | described-by Ψ = Decisions.ends-apart decisions Ψ
