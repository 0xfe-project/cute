module Terms.Carrying where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Functions
open import Syntax.Kan
open import Terms.TypesEqual
open import Terms.Equivalences

opaque
  -- Carrying elements along a line of types, as a function to a type that is equal to the last one
  along-map : (L : Ty (Γ ▷I) i) {B : Ty Γ i} → B ≡ L [ ⟨ finish ⟩I ]T → C ≡ Arrow (L [ ⟨ start ⟩I ]T) B → Tm Γ C
  along-map L b e = lam (transp (L [ p ↑I ]T) start (unchanging-nowhere {A = L [ p ↑I ]T}) (q refl) (cong (_[ p ]T) b)) e

  along-map-is : (L : Ty (Γ ▷I) i) {B : Ty Γ i} (b : B ≡ L [ ⟨ finish ⟩I ]T) → along-map L b refl ≡ lam (transp (L [ p ↑I ]T) start (unchanging-nowhere {A = L [ p ↑I ]T}) (q refl) (cong (_[ p ]T) b)) refl
  along-map-is L b = refl

  along-map[] : {L : Ty (Γ ▷I) i} {B C : Ty Γ i} {b : B ≡ L [ ⟨ finish ⟩I ]T} {e : C ≡ Arrow (L [ ⟨ start ⟩I ]T) B} {σ : Sub Δ Γ} {X : Ty Δ i} {e' : X ≡ C [ σ ]T} →
    along-map L {B} b e [ σ ] e' ≡ along-map (L [ σ ↑I ]T) {B [ σ ]T} (cong (_[ σ ]T) b) (trans e' (cong (_[ σ ]T) e))
  along-map[] = refl

  call-along : (L : Ty (Γ ▷I) i) {B : Ty Γ i} (b : B ≡ L [ ⟨ finish ⟩I ]T) (x : Tm Γ (L [ ⟨ start ⟩I ]T)) → call {T = L [ ⟨ start ⟩I ]T} {B} (along-map L b refl) x ≡ transp L start (unchanging-nowhere {A = L}) x b
  call-along L b x = refl
{-# REWRITE along-map[] #-}
