import Cubes.Decisions

module Valued.PathType (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Syntax.PathOperations
open import Cubes.Base Variables
open import Cubes.Forms
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables
open import Valued.Cubes Variables
open import Valued.Operations Variables
open import Valued.Ends Variables decisions
open import Valued.EndPoints Variables decisions
open import Valued.PathMoves Variables decisions
open import Valued.PathLaws Variables decisions
open import Valued.CompletedPaths Variables decisions
open Complete-path using (complete-path; complete-path-reached)
open import Valued.Packing Variables
open import Valued.Kept Variables decisions
open import Valued.Packed Variables decisions

-- Carrying paths, known only by its laws
opaque
  carryᴱ : {Γ : Conᵛ} (P : Endsᵛ (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) → Unchangingₑᵛ P r → Tmᵛ Γ (Pathsᵛ P [ ⟨ start ⟩Iᵛ ]ᵛᵀ) → Tmᵛ Γ (Pathsᵛ P [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)
  carryᴱ P r c t = Carry-pathᵛ.carried P r c t

  carryᴱ-syn : {Γ : Conᵛ} (P : Endsᵛ (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) (c : Unchangingₑᵛ P r) (t : Tmᵛ Γ (Pathsᵛ P [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) (c' : Unchanging ⌊ Pathsᵛ P ⌋ᵀ r) → ⌊ carryᴱ P r c t ⌋ᵗ ≡ transp ⌊ Pathsᵛ P ⌋ᵀ r c' ⌊ t ⌋ᵗ refl
  carryᴱ-syn P r c t c' = trans (syn-carried-path P r c t) (sym (transp-Path (plain-ends P) r c' (plain-unchanging-ends P r c t) ⌊ t ⌋ᵗ))

  carryᴱ-moved : {Γ Δ : Conᵛ} (P : Endsᵛ (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) (c : Unchangingₑᵛ P r) (t : Tmᵛ Γ (Pathsᵛ P [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) (σ : Subᵛ Δ Γ) (c' : Unchangingₑᵛ (P [ σ ↑Iᵛ ]ₑᵛ) (r [ ⌊ σ ⌋ˢ ]I)) →
    carryᴱ P r c t [ σ ]ᵛ refl ≡ω carryᴱ (P [ σ ↑Iᵛ ]ₑᵛ) (r [ ⌊ σ ⌋ˢ ]I) c' (t [ σ ]ᵛ refl)
  carryᴱ-moved P r c t σ c' = carried-path-moved P r c t σ

  carryᴱ-reached : {Γ : Conᵛ} (P : Endsᵛ (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) (c : Unchangingₑᵛ P r) (t : Tmᵛ Γ (Pathsᵛ P [ ⟨ start ⟩Iᵛ ]ᵛᵀ)) → r ≡ finish → (e : Pathsᵛ P [ ⟨ finish ⟩Iᵛ ]ᵛᵀ ≡ω Pathsᵛ P [ ⟨ start ⟩Iᵛ ]ᵛᵀ) →
    carryᴱ P r c t ≡ω t [ idᵛ ]ᵛ e
  carryᴱ-reached P r c t f e = carried-path-reached P r c t f e

-- Composing paths, known only by its laws
module _ {Γ : Conᵛ} {i : Nat} (Q : Endsᵛ Γ i) {r : Int ⌊ Γ ⌋} {s : Int (⌊ Γ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γ ▷Iᵛ ▷Fᵛ s) (Pathsᵛ Q [ pIᵛ ∘ᵛ pFᵛ {r = s} ]ᵛᵀ)) (a : Tmᵛ Γ (Pathsᵛ Q))
    (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) where
  opaque
    joinᴱ : Tmᵛ Γ (Pathsᵛ Q)
    joinᴱ = Join-pathᵛ.joined Q {r} {s} c u a b

    joinᴱ-is : joinᴱ ≡ω Join-pathᵛ.joined Q {r} {s} c u a b
    joinᴱ-is = refl

    joinᴱ-syn : (b' : ⌊ a ⌋ᵗ [ pF {r = r} ] refl ≡ ⌊ u ⌋ᵗ [ sides-start c ] refl) → ⌊ joinᴱ ⌋ᵗ ≡ comp {X = ⌊ Pathsᵛ Q ⌋ᵀ} {A = ⌊ Pathsᵛ Q ⌋ᵀ} {r} {s} c ⌊ u ⌋ᵗ ⌊ a ⌋ᵗ b' refl
    joinᴱ-syn b' = trans (syn-joined-path Q {r} {s} c u a b) (sym (comp-Path (plain-ends Q) {r} {s} c ⌊ u ⌋ᵗ ⌊ a ⌋ᵗ b'))

    joinᴱ-reached : (f : r ≡ finish) → joinᴱ ≡ω u [ sides-finishᵛ {r = r} {s} c f ]ᵛ refl
    joinᴱ-reached f = joined-path-reached Q {r} {s} c u a b f

    joinᴱ-moved : {Δ : Conᵛ} (σ : Subᵛ Δ Γ) → joinᴱ [ σ ]ᵛ refl ≡ω
      Join-pathᵛ.joined (Q [ σ ]ₑᵛ) {r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (a [ σ ]ᵛ refl) (moved-terms (_↑Fᵛ {r = r} σ) b)
    joinᴱ-moved σ = joined-path-moved Q {r} {s} c u a b σ

-- The type of paths over a cube, with its operations
module _ (Q : Endsᵛ (yoᵛ Ψ) i) where
  path-operations : Operations (Pathsᵛ Q)
  built path-operations Φ ρ = paths (⌊ type-of (over Q) ⌋ᵀ [ ρ ↑I ]T) (⌊ left Q ⌋ᵗ [ ρ ] refl) (⌊ right Q ⌋ᵗ [ ρ ] refl)
  stays path-operations = Same-endsᵛ Q
  stays-shift path-operations Φ ρ e Φ' δ k = transω (congω (_[ onᵛ {yoᵛ (Φ' +)} {Φ +} ((δ ∘ pI) ,I k) ]ₑᵛ) e) (symω (congω (_[ onᵛ {yoᵛ (Φ' +)} {Φ +} ((δ ∘ pI) ,I (k [ ⟨ start ⟩I ∘ pI ]I)) ]ₑᵛ) e))
  stays-const path-operations Φ ρ = refl
  stays-type path-operations Φ ρ e = congω Pathsᵛ e
  carriedᵒ path-operations Φ ρ r h t = carryᴱ (Q [ onᵛ {yoᵛ Φ ▷Iᵛ} ρ ]ₑᵛ) r (same-end-lines Q ρ r h) t
  carried-syn path-operations Φ ρ r h t c = carryᴱ-syn (Q [ onᵛ {yoᵛ Φ ▷Iᵛ} ρ ]ₑᵛ) r (same-end-lines Q ρ r h) t c
  carried-shift path-operations Φ ρ r h t Φ' δ = carryᴱ-moved (Q [ onᵛ {yoᵛ Φ ▷Iᵛ} ρ ]ₑᵛ) r (same-end-lines Q ρ r h) t (onᵛ δ) _
  carried-reached path-operations Φ ρ r h t f e = carryᴱ-reached (Q [ onᵛ {yoᵛ Φ ▷Iᵛ} ρ ]ₑᵛ) r (same-end-lines Q ρ r h) t f e
  joinedᵒ path-operations Φ ρ {r} {s} c u a b = joinᴱ (Q [ onᵛ ρ ]ₑᵛ) {r} {s} c u a b
  joined-syn path-operations Φ ρ {r} {s} c u a b b' = joinᴱ-syn (Q [ onᵛ ρ ]ₑᵛ) {r} {s} c u a b b'
  joined-shift path-operations Φ ρ {r} {s} c u a b Φ' δ b' = transω (joinᴱ-moved (Q [ onᵛ ρ ]ₑᵛ) {r} {s} c u a b (onᵛ δ))
    (symω (joinᴱ-is (Q [ onᵛ (ρ ∘ δ) ]ₑᵛ) {r [ δ ]I} {s [ δ ↑I ]I} (cong (_[ δ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (onᵛ δ ↑Iᵛ) ]ᵛ refl) (a [ onᵛ δ ]ᵛ refl) b'))
  joined-reached path-operations Φ ρ {r} {s} c u a b f = joinᴱ-reached (Q [ onᵛ ρ ]ₑᵛ) {r} {s} c u a b f
  completedᵒ path-operations v Φ ρ K u = complete-path v (Q [ onᵛ ρ ]ₑᵛ) K u
  completed-syn path-operations v Φ ρ K u = complete-path-syn v (Q [ onᵛ ρ ]ₑᵛ) K u
  completed-shift path-operations v Φ ρ K u Φ' δ = complete-path-moved v (Q [ onᵛ ρ ]ₑᵛ) K u (onᵛ δ)
  completed-reached path-operations v Φ ρ K u f = complete-path-reached v (Q [ onᵛ ρ ]ₑᵛ) K u f

-- The type of paths, with its operations
opaque
  Pathᴷ : Endsᵛ Γᵛ i → Kan Γᵛ i
  Pathᴷ Q = pack (packed (Pathsᵛ Q) (λ Ψ σ → moves-from (path-operations (Q [ σ ]ₑᵛ))) (λ Ψ σ Φ ρ → refl) (λ Ψ σ Φ ρ → same-moving path-operations))

  Pathᴷ-[] : (Q : Endsᵛ Γᵛ i) (σ : Subᵛ Δᵛ Γᵛ) → Pathᴷ Q [ σ ]ᴷᵛ ≡ω Pathᴷ (Q [ σ ]ₑᵛ)
  Pathᴷ-[] Q σ = refl

  Pathᴷ-type : {Q : Endsᵛ Γᵛ i} → type-of (Pathᴷ Q) ≡ω Pathsᵛ Q
  Pathᴷ-type = refl
  Pathᴷ[] : {Q : Endsᵛ Γᵛ i} {σ : Subᵛ Δᵛ Γᵛ} → Pathᴷ Q [ σ ]ᴷᵛ ≡ω Pathᴷ (Q [ σ ]ₑᵛ)
  Pathᴷ[] = refl
{-# REWRITE Pathᴷ-type Pathᴷ[] #-}

ends-stay : (Q : Endsᵛ Γᵛ i) → Q [ idᵛ ]ₑᵛ ≡ω Q
ends-stay Q = refl

-- Its operations over a cube are the ones it is given with.
opaque
  unfolding Pathᴷ

  path-moves-there : (Q : Endsᵛ (yoᵛ Ψ) i) → movesᵛ (Pathᴷ Q) ≡ moves-from (path-operations (Q [ idᵛ ]ₑᵛ))
  path-moves-there Q = moves-pack _

path-moves : (Q : Endsᵛ (yoᵛ Ψ) i) → movesᵛ (Pathᴷ Q) ≡ moves-from (path-operations Q)
path-moves Q = same-there (ends-stay Q) (path-moves-there (Q [ idᵛ ]ₑᵛ))
  where
  same-there : {Q G : Endsᵛ (yoᵛ Ψ) i} → Q ≡ω G → movesᵛ (Pathᴷ Q) ≡ moves-from (path-operations Q) → movesᵛ (Pathᴷ G) ≡ moves-from (path-operations G)
  same-there refl same = same
