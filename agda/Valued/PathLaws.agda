import Cubes.Decisions

module Valued.PathLaws (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Terms.EndFaces
open import Syntax.Paths
open import Syntax.Kan
open import Terms.CarriedPaths using (Ends; Unchangingₑ)
import Terms.CarriedPaths
import Terms.PathSides
import Terms.PathMoves
import Terms.Along
open import Syntax.PathOperations
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Paths Variables
open import Valued.Moves Variables
open import Valued.Joins Variables
open import Valued.Along Variables decisions using (module Alongᵛ)
open import Valued.Changed Variables decisions
open import Valued.Ends Variables decisions
open import Valued.PathSides Variables decisions
open import Valued.PathResults Variables decisions using (same-along; path-reached; syn-sides; at-moved; composed-moved; module After)
open import Valued.PathMoves Variables decisions

-- Without the values, a path given by its points is the path given by the points without values.
syn-along-ends : (Q : Endsᵛ Δᵛ i) (w : Tmᵛ (Δᵛ ▷Iᵛ) (type-of (over Q))) (e : (k : Int ⌊ Δᵛ ⌋) (h : at-ends k ≡ finish) → w [ ⟨ k ⟩Iᵛ ]ᵛ refl ≡ω ends Q k h)
  {w' : Tm (⌊ Δᵛ ⌋ ▷I) ⌊ type-of (over Q) ⌋ᵀ} (e' : (k : Int ⌊ Δᵛ ⌋) (h : at-ends k ≡ finish) → w' [ ⟨ k ⟩I ] refl ≡ Terms.CarriedPaths.ends (plain-ends Q) k h) →
  ⌊ w ⌋ᵗ ≡ w' → ⌊ along-ends Q w e ⌋ᵗ ≡ Terms.PathSides.along-ends (plain-ends Q) w' e'
syn-along-ends Q w e e' refl = refl

along-ends-moved : (Q : Endsᵛ Γᵛ i) (σ : Subᵛ Δᵛ Γᵛ) (w : Tmᵛ (Γᵛ ▷Iᵛ) (type-of (over Q))) (e : (k : Int ⌊ Γᵛ ⌋) (h : at-ends k ≡ finish) → w [ ⟨ k ⟩Iᵛ ]ᵛ refl ≡ω ends Q k h)
  {w' : Tmᵛ (Δᵛ ▷Iᵛ) (type-of (over Q) [ σ ↑Iᵛ ]ᵛᵀ)} (e' : (k : Int ⌊ Δᵛ ⌋) (h : at-ends k ≡ finish) → w' [ ⟨ k ⟩Iᵛ ]ᵛ refl ≡ω ends (Q [ σ ]ₑᵛ) k h) →
  w [ σ ↑Iᵛ ]ᵛ refl ≡ω w' → along-ends Q w e [ σ ]ᵛ refl ≡ω along-ends (Q [ σ ]ₑᵛ) w' e'
along-ends-moved Q σ w e e' refl = refl

module _ {Γ : Conᵛ} {i : Nat} (P : Endsᵛ (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) (c : Unchangingₑᵛ P r) (t : Tmᵛ Γ (Pathsᵛ P [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) where
  module Here = Carry-pathᵛ P r c t

  plain-unchanging-ends : Unchangingₑ (plain-ends P) r
  plain-unchanging-ends = plain-same c
    where
    plain-same : ∀ {Γᵛ} {F G : Endsᵛ Γᵛ i} → F ≡ω G → plain-ends F ≡ plain-ends G
    plain-same refl = refl

  module Plain = Terms.PathMoves.Carry-path (plain-ends P) r plain-unchanging-ends ⌊ t ⌋ᵗ

  syn-carried-line : ⌊ Here.carried-line ⌋ᵗ ≡ Plain.carried-line
  syn-carried-line = trans (same-terms Here.carried-line-is) (trans (syn-along-changed Here.line {Here.face} {Here.faces} Here.on-line Here.sides Here.base Here.meet {Plain.sides} {Plain.base} Plain.meet (syn-sides P {r} {r [ pI ]I} refl Here.staying t refl) refl) (sym Plain.carried-line-is))

  syn-carried-path : ⌊ Here.carried ⌋ᵗ ≡ Plain.carried
  syn-carried-path = syn-along-ends (P [ ⟨ finish ⟩Iᵛ ]ₑᵛ) Here.carried-line (Here.Result.at-end Here.carried-line Here.line-reached) (Plain.Result.at-end Plain.carried-line Plain.line-reached) syn-carried-line

  carried-path-reached : r ≡ finish → (e : Pathsᵛ P [ ⟨ finish ⟩Iᵛ ]ᵛᵀ ≡ω Pathsᵛ P [ ⟨ start ⟩Iᵛ ]ᵛᵀ) → Here.carried ≡ω t [ idᵛ ]ᵛ e
  carried-path-reached f e = transω (result-reached f) (given-there e)
    where
    given-there : (e : Pathsᵛ P [ ⟨ finish ⟩Iᵛ ]ᵛᵀ ≡ω Pathsᵛ P [ ⟨ start ⟩Iᵛ ]ᵛᵀ) → Here.staying [ sides-finishᵛ {r = r} {r [ pI ]I} refl f ]ᵛ refl ≡ω t [ idᵛ ]ᵛ e
    given-there e = refl
    result-reached : (f : r ≡ finish) → Here.carried ≡ω Here.staying [ sides-finishᵛ {r = r} {r [ pI ]I} refl f ]ᵛ refl
    result-reached f = path-reached P {r} {r [ pI ]I} refl Here.staying t refl Here.carried-line Here.line-reached f

  module _ {Δ : Conᵛ} (σ : Subᵛ Δ Γ) where
    module Moved = Carry-pathᵛ (P [ σ ↑Iᵛ ]ₑᵛ) (r [ ⌊ σ ⌋ˢ ]I) (congω (_[ (_↑Fᵛ {r = r} σ) ↑Iᵛ ]ₑᵛ) c) (t [ σ ]ᵛ refl)

    carried-line-moved : Here.carried-line [ σ ↑Iᵛ ]ᵛ refl ≡ω Moved.carried-line
    carried-line-moved = transω (moved-terms (σ ↑Iᵛ) Here.carried-line-is) (transω points-moved (symω Moved.carried-line-is))
      where
      points-moved : Here.carried-points [ σ ↑Iᵛ ]ᵛ refl ≡ω Moved.carried-points
      points-moved = composed-moved P {r} {r [ pI ]I} refl Here.staying t refl σ

    carried-path-moved : Here.carried [ σ ]ᵛ refl ≡ω Moved.carried
    carried-path-moved = along-ends-moved (P [ ⟨ finish ⟩Iᵛ ]ₑᵛ) σ Here.carried-line (Here.Result.at-end Here.carried-line Here.line-reached) (Moved.Result.at-end Moved.carried-line Moved.line-reached) carried-line-moved

module _ {Γ : Conᵛ} {i : Nat} (Q : Endsᵛ Γ i) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (Pathsᵛ Q [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (Pathsᵛ Q))
    (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) where
  module Joining = Join-pathᵛ Q {r} {s} c u a b
  module Plain-joining = Terms.PathMoves.Join-path (plain-ends Q) {r} {s} c ⌊ u ⌋ᵗ ⌊ a ⌋ᵗ (same-terms b)

  syn-joined-line : ⌊ Joining.joined-line ⌋ᵗ ≡ Plain-joining.joined-line
  syn-joined-line = trans (same-terms Joining.joined-line-is) (trans (syn-comp-in (over Q) {Joining.line} Joining.same-line Plain-joining.same-line {Joining.face} {Joining.faces} Joining.on-line Joining.sides Joining.base Joining.meet
    {Plain-joining.sides} {Plain-joining.base} Plain-joining.meet (syn-sides (Q [ pIᵛ ]ₑᵛ) {r} {s} c u a b) refl) (sym Plain-joining.joined-line-is))

  syn-joined-path : ⌊ Joining.joined ⌋ᵗ ≡ Plain-joining.joined
  syn-joined-path = syn-along-ends Q Joining.joined-line (Joining.Result.at-end Joining.joined-line Joining.line-reached) (Plain-joining.Result.at-end Plain-joining.joined-line Plain-joining.line-reached) syn-joined-line

  joined-path-reached : (f : r ≡ finish) → Joining.joined ≡ω u [ sides-finishᵛ {r = r} {s} c f ]ᵛ refl
  joined-path-reached f = path-reached (Q [ pIᵛ ]ₑᵛ) {r} {s} c u a b Joining.joined-line Joining.line-reached f

  module _ {Δ : Conᵛ} (σ : Subᵛ Δ Γ) where
    module Moved-joining = Join-pathᵛ (Q [ σ ]ₑᵛ) {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (a [ σ ]ᵛ refl) (moved-terms (_↑Fᵛ {r = r} σ) b)

    joined-line-moved : Joining.joined-line [ σ ↑Iᵛ ]ᵛ refl ≡ω Moved-joining.joined-line
    joined-line-moved = transω (moved-terms (σ ↑Iᵛ) Joining.joined-line-is) (transω points-moved (symω Moved-joining.joined-line-is))
      where
      sides-moved : ∀ {Θ} (τ : Subᵛ Θ (Δ ▷Iᵛ ▷Iᵛ)) (g : Moved-joining.faces [ ⌊ τ ⌋ˢ ]I ≡ finish) →
        Joining.sides [ _,Fᵛ_ {r = Joining.faces} ((σ ↑Iᵛ ↑Iᵛ) ∘ᵛ τ) g ]ᵛ refl ≡ω Moved-joining.sides [ _,Fᵛ_ {r = Moved-joining.faces} τ g ]ᵛ refl
      sides-moved τ g = at-moved (Q [ pIᵛ ]ₑᵛ) {r} {s} c u a b σ τ g
      points-moved : Joining.joined-points [ σ ↑Iᵛ ]ᵛ refl ≡ω Moved-joining.joined-points
      points-moved = comp-in-changed (σ ↑Iᵛ) (over Q) {Joining.line} Joining.same-line Moved-joining.same-line {Joining.face} {Joining.faces} Joining.on-line Joining.sides Joining.base Joining.meet
        Moved-joining.sides Moved-joining.base Moved-joining.meet sides-moved refl

    joined-path-moved : Joining.joined [ σ ]ᵛ refl ≡ω Moved-joining.joined
    joined-path-moved = along-ends-moved Q σ Joining.joined-line (Joining.Result.at-end Joining.joined-line Joining.line-reached) (Moved-joining.Result.at-end Moved-joining.joined-line Moved-joining.line-reached) joined-line-moved
