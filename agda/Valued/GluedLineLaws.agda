import Cubes.Decisions

module Valued.GluedLineLaws (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Always
open import Terms.Equivalences using (call)
open import Terms.Gluing using (Gluing; _[_]ᴳ)
import Terms.Ways
open Terms.Ways using (Meeting)
open import Syntax.Kan using (Unchanging)
open import Syntax.Glued using (Glued)
open import Terms.GluedLine using (module Glued-line)
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables using (same-terms; moved-terms)
open import Valued.Equivalences Variables decisions
open import Valued.Gluings Variables decisions
open import Valued.GluedType Variables decisions
open import Valued.Glue Variables decisions
open import Valued.GluedTerms Variables decisions
open import Valued.GluedWhole Variables decisions
open import Valued.GluedSides Variables decisions using (at-topᵛ; mapped; unglue-topᵛ)
open import Valued.Ways Variables decisions
open import Valued.Covering Variables decisions using (unchanging-nowhereᵛ)
open import Valued.WaysLaws Variables decisions
open import Valued.GluedLine Variables decisions

-- The terms of the values are those defined without values.
module _ {Γ : Conᵛ} {i : Nat} (g : Gluingᵛ (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) (c : Unchangingᴳᵛ g r) (t : Tmᵛ Γ (Gluedᵛ (g [ ⟨ start ⟩Iᵛ ]ᴳᵛ))) where
  open Glued-lineᵛ g r c t

  private module P = Glued-line ⌊ g ⌋ᴳ r

  module _ (c' : Unchanging (Glued ⌊ g ⌋ᴳ) r) where
    opaque
      unfolding still-line

      syn-still-line : ⌊ still-line ⌋ᵗ ≡ P.still-line c' ⌊ t ⌋ᵗ
      syn-still-line = refl

    syn-top-way : ⌊ top-way ⌋ᵗ ≡ P.top-way c' ⌊ t ⌋ᵗ
    syn-top-way = syn-forth T (r [ pF ]I) T-unchanging {top-start}

    syn-top-line : ⌊ top-line ⌋ᵗ ≡ P.top-line c' ⌊ t ⌋ᵗ
    syn-top-line = cong (call {T = ⌊ type-of T ⌋ᵀ} {⌊ type-of B [ pFᵛ {r = o} ↑Iᵛ ]ᵛᵀ ⌋ᵀ} (⌊ mapᵛ g ⌋ᵗ [ ⌊ whole-face ⌋ˢ ] refl)) syn-top-way

    syn-still-arrives : ⌊ still-arrives ⌋ᵗ ≡ P.still-arrives c' ⌊ t ⌋ᵗ
    syn-still-arrives = trans (syn-arrive (B [ pFᵛ {r = r} ↑Iᵛ ]ᴷᵛ) {still-line}) (cong (Terms.Ways.arrive ⌊ type-of B [ pFᵛ {r = r} ↑Iᵛ ]ᵛᵀ ⌋ᵀ) syn-still-line)

    syn-top-arrives : ⌊ top-arrives ⌋ᵗ ≡ P.top-arrives c' ⌊ t ⌋ᵗ
    syn-top-arrives = trans (syn-arrive (B [ pFᵛ {r = o} ↑Iᵛ ]ᴷᵛ) {top-line}) (cong (Terms.Ways.arrive ⌊ type-of B [ pFᵛ {r = o} ↑Iᵛ ]ᵛᵀ ⌋ᵀ) syn-top-line)

    opaque
      unfolding Glued-line.middle

      syn-middle : ⌊ middleᵛ ⌋ᵗ ≡ P.middle c' ⌊ t ⌋ᵗ
      syn-middle = trans (same-terms middleᵛ-is) (syn-compose-from (B [ ⟨ finish ⟩Iᵛ ]ᴷᵛ) r o still-arrives top-arrives middle-base middle-meetingᵛ syn-still-arrives syn-top-arrives (P.middle-meeting c' ⌊ t ⌋ᵗ))

-- The line is moved along a replacement of variables.
module Moved-lineᵛ {Γ Δ : Conᵛ} {i : Nat} (g : Gluingᵛ (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) (c : Unchangingᴳᵛ g r) (t : Tmᵛ Γ (Gluedᵛ (g [ ⟨ start ⟩Iᵛ ]ᴳᵛ))) (σ : Subᵛ Δ Γ) (c' : Unchangingᴳᵛ (g [ σ ↑Iᵛ ]ᴳᵛ) (r [ ⌊ σ ⌋ˢ ]I)) where
  private
    module G = Glued-lineᵛ g r c t
    module D = Glued-lineᵛ (g [ σ ↑Iᵛ ]ᴳᵛ) (r [ ⌊ σ ⌋ˢ ]I) c' (t [ σ ]ᵛ refl)

  top-way[] : G.top-way [ _↑Fᵛ {r = G.o} σ ↑Iᵛ ]ᵛ refl ≡ω D.top-way
  top-way[] = forth-moved G.T (r [ pF ]I) G.T-unchanging G.top-start (_↑Fᵛ {r = G.o} σ)

  top-line[] : G.top-line [ _↑Fᵛ {r = G.o} σ ↑Iᵛ ]ᵛ refl ≡ω D.top-line
  top-line[] = congω (mapped (g [ σ ↑Iᵛ ]ᴳᵛ) D.whole-face) top-way[]

  -- The given element at a place of the line that comes from the new variables
  given-moved : ∀ {Θ} (τ : Subᵛ Θ Δ) (f : r [ ⌊ σ ∘ᵛ τ ⌋ˢ ]I ≡ finish) (k : Int ⌊ Θ ⌋) → G.here (σ ∘ᵛ τ) f k ≡ω D.here τ f k
  given-moved τ f k = refl

  still-line[] : G.still-line [ _↑Fᵛ {r = r} σ ↑Iᵛ ]ᵛ refl ≡ω D.still-line
  still-line[] = transω (G.still-line-at (σ ∘ᵛ pFᵛ {r = r [ ⌊ σ ⌋ˢ ]I} ∘ᵛ pIᵛ) (cong (_[ pI ]I) on-face) qI)
    (transω (congω (λ v → unglueᵛ (g [ (σ ∘ᵛ pFᵛ {r = r [ ⌊ σ ⌋ˢ ]I} ∘ᵛ pIᵛ) ,Iᵛ qI ]ᴳᵛ) v refl) (given-moved (pFᵛ {r = r [ ⌊ σ ⌋ˢ ]I} ∘ᵛ pIᵛ) (cong (_[ pI ]I) (on-face {r = r [ ⌊ σ ⌋ˢ ]I})) qI))
      (symω D.still-line-is))

  still-arrives[] : G.still-arrives [ _↑Fᵛ {r = r} σ ↑Iᵛ ]ᵛ refl ≡ω D.still-arrives
  still-arrives[] = transω (arrive-moved (G.B [ pFᵛ {r = r} ↑Iᵛ ]ᴷᵛ) G.still-line (_↑Fᵛ {r = r} σ)) (congω (arriveᵛ (D.B [ pFᵛ {r = r [ ⌊ σ ⌋ˢ ]I} ↑Iᵛ ]ᴷᵛ)) still-line[])

  top-arrives[] : G.top-arrives [ _↑Fᵛ {r = G.o} σ ↑Iᵛ ]ᵛ refl ≡ω D.top-arrives
  top-arrives[] = transω (arrive-moved (G.B [ pFᵛ {r = G.o} ↑Iᵛ ]ᴷᵛ) G.top-line (_↑Fᵛ {r = G.o} σ)) (congω (arriveᵛ (D.B [ pFᵛ {r = D.o} ↑Iᵛ ]ᴷᵛ)) top-line[])

  middle[] : G.middleᵛ [ σ ]ᵛ refl ≡ω D.middleᵛ
  middle[] = transω (moved-terms σ G.middleᵛ-is) (transω (compose-moved-to (G.B [ ⟨ finish ⟩Iᵛ ]ᴷᵛ) r G.o G.still-arrives G.top-arrives G.middle-base G.middle-meetingᵛ σ still-arrives[] top-arrives[] D.middle-meetingᵛ) (symω D.middleᵛ-is))
