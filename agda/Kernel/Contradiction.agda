module Kernel.Contradiction where

open import Equality
open import Syntax.Contexts
open import Syntax.Faces
open import Syntax.Functions
open import Syntax.Places
open import Syntax.Universes
open import Kernel.Parts

-- Where the start is the finish, all types of one size are the same.
all-same : start {Γ} ≡ finish → (A B : Ty Γ i) → A ≡ B
all-same {i = i} e A B = cong El (trans (sym (absurd-any {A = U i} e (code A refl))) (absurd-any {A = U i} e (code B refl)))

contradiction : Equal-parts → Never
contradiction parts = Equal-parts.functions-apart parts {Γ = ◇ ▷F start} {i = 0} {A = U 0} {B = U 0} (all-same (on-face {r = start}) _ _)

-- The three parts of the assumption about equal parts do hold there.
functions-there : start {Γ} ≡ finish → {A A' : Ty Γ i} {B : Ty (Γ ▷ A) i} {B' : Ty (Γ ▷ A') i} → dependent A B ≡ dependent A' B'
functions-there {Γ = Γ} {i} e {A} {A'} {B} {B'} = by (all-same e A A') B B'
  where
  by : ∀ {A A'} → A ≡ A' → (B : Ty (Γ ▷ A) i) (B' : Ty (Γ ▷ A') i) → dependent A B ≡ dependent A' B'
  by refl B B' = cong (dependent _) (all-same (cong (_[ p ]I) e) B B')
