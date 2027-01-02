module Syntax.PathOperations where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Paths
open import Syntax.Kan
open import Terms.CarriedPaths
open import Terms.PathMoves

-- Carrying a path is composing its points along the line, with the ends of the path as further sides.
postulate
  transp-Path : {Γ : Con} {i : Nat} (P : Ends (Γ ▷I) i) (r : Int Γ) (c : Unchanging (Paths-in P) r) (c₃ : Unchangingₑ P r) (t : Tm Γ (Paths-in P [ ⟨ start ⟩I ]T)) →
    transp {Γ} {i} {Paths-in P [ ⟨ finish ⟩I ]T} (Paths-in P) r c t refl ≡ Carry-path.carried {Γ} {i} P r c₃ t

-- Composing paths is composing their points, with the ends of the paths as further sides.
postulate
  comp-Path : {Γ : Con} {i : Nat} (Q : Ends Γ i) {r : Int Γ} {s : Int (Γ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Γ ▷I ▷F s) (Paths-in Q [ pI ∘ pF ]T)) (a : Tm Γ (Paths-in Q))
    (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl) → comp {Γ} {i} {Paths-in Q} {A = Paths-in Q} {r} {s} c u a b refl ≡ Join-path.joined {Γ} {i} Q {r} {s} c u a b
