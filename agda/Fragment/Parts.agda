module Fragment.Parts where

open import Fragment.Contexts
open import Fragment.Places

data Dependent (Γ : Con) (i : Nat) : Set where
  dependent : (A : Ty Γ i) → Ty (Γ ▷ A) i → Dependent Γ i

data Between (Γ : Con) (i : Nat) : Set where
  between-ends : (A : Ty (Γ ▷I) i) → Tm Γ (A [ ⟨ start ⟩I ]T) → Tm Γ (A [ ⟨ finish ⟩I ]T) → Between Γ i

data Never : Prop where
