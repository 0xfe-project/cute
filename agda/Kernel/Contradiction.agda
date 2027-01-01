module Kernel.Contradiction where

open import Equality
open import Syntax.Contexts
open import Syntax.Faces
open import Syntax.Functions
open import Syntax.Pairs
open import Syntax.Paths
open import Syntax.Places
open import Syntax.Universes
open import Kernel.Parts

-- Where the start is the finish, all types of one size are the same.
all-same : start {Γ} ≡ finish → (A B : Ty Γ i) → A ≡ B
all-same {i = i} e A B = cong El (trans (sym (absurd-any {A = U i} e (code A refl))) (absurd-any {A = U i} e (code B refl)))

-- The same assumption for all contexts, where no context may have a universe that is a type of functions, pairs or paths. It is contradictory.
record Equal-parts : Prop where
  field
    of-functions : {A A' : Ty Γ i} {B : Ty (Γ ▷ A) i} {B' : Ty (Γ ▷ A') i} → Π A B ≡ Π A' B' → dependent A B ≡ dependent A' B'
    of-pairs : {A A' : Ty Γ i} {B : Ty (Γ ▷ A) i} {B' : Ty (Γ ▷ A') i} → Σ A B ≡ Σ A' B' → dependent A B ≡ dependent A' B'
    of-paths : {A A' : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} {s' : Tm Γ (A' [ ⟨ start ⟩I ]T)}
      {e' : Tm Γ (A' [ ⟨ finish ⟩I ]T)} → Path A s e ≡ Path A' s' e' → between A s e ≡ between A' s' e'
    functions-apart : {A : Ty Γ (suc i)} {B : Ty (Γ ▷ A) (suc i)} → U i ≡ Π A B → Never
    pairs-apart : {A : Ty Γ (suc i)} {B : Ty (Γ ▷ A) (suc i)} → U i ≡ Σ A B → Never
    paths-apart : {A : Ty (Γ ▷I) (suc i)} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} → U i ≡ Path A s e → Never

contradiction : Equal-parts → Never
contradiction parts = Equal-parts.functions-apart parts {Γ = ◇ ▷F start} {i = 0} {A = U 0} {B = U 0} (all-same (on-face {r = start}) _ _)

-- The three parts of the assumption about equal parts do hold there.
functions-there : start {Γ} ≡ finish → {A A' : Ty Γ i} {B : Ty (Γ ▷ A) i} {B' : Ty (Γ ▷ A') i} → dependent A B ≡ dependent A' B'
functions-there {Γ = Γ} {i} e {A} {A'} {B} {B'} = by (all-same e A A') B B'
  where
  by : ∀ {A A'} → A ≡ A' → (B : Ty (Γ ▷ A) i) (B' : Ty (Γ ▷ A') i) → dependent A B ≡ dependent A' B'
  by refl B B' = cong (dependent _) (all-same (cong (_[ p ]I) e) B B')
