module Fragment.Model.Sorts where

open import Equality
open import Fragment.Contexts

infixr 3 _,_
record Σω (A : Set) (B : A → Setω) : Setω where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σω public

fstω : {A : Set} {B : A → Setω} {x y : Σω A B} → x ≡ω y → fst x ≡ fst y
fstω refl = refl

-- What is said about every context, substitution, type, term and place
record Sorts : Setω₂ where
  field
    Conᴹ : Con → Setω₁
    Subᴹ : Conᴹ Δ → Conᴹ Γ → Sub Δ Γ → Setω
    Tyᴹ  : Conᴹ Γ → (i : Nat) → Ty Γ i → Setω
    Tmᴹ  : (Γᴹ : Conᴹ Γ) {A : Ty Γ i} → Tyᴹ Γᴹ i A → Tm Γ A → Setω
    Intᴹ : Conᴹ Γ → Int Γ → Setω
