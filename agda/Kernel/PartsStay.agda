module Kernel.PartsStay where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Kan using (Unchanging)
open import Terms.Larger using (larger)
open import Terms.TwoUniverses using (Π; Σ)
open import Terms.SolvedFaces
open import Terms.PartsOnFaces
open import Terms.EndsOnFaces using (paths-stay)
open import Terms.CarriedPaths using (Ends; Paths-in; Unchangingₑ)
open import Terms.CarriedFunctionsApplied using (parts; Unchanging-parts)
open import Kernel.Heff hiding (Int)
open import Kernel.Worlds
open import Kernel.Mentioned
open import Kernel.SolvedFaces
open import Kernel.IntervalCorrect using (module Meaning)
import Kernel.Interval as K

private variable
  o : Outline

-- Every point of the kernel is a union of faces, and each of them can be solved.
solve-faces : {ρ : World (context o)} → (∀ n {r} → ρ n ≡ place r → Simple o r) → ∀ fs → Every (Mentions.Face-in (Places-of ρ)) fs → Solvable o (Meaning.faces (given ρ) fs)
solve-faces h [] m = nowhere
solve-faces {ρ = ρ} h (f ∷ fs) m = either (one (solve-face (given ρ) f (each-simple h f (first-of m)))) (solve-faces h fs (rest-of m))

solve-point : {ρ : World (context o)} → (∀ n {r} → ρ n ≡ place r → Simple o r) → ∀ {r k} → Point-is ρ r k → Solvable o k
solve-point {o} {ρ} h {K.Join fs} {k} p = carry₀ (λ k _ → Solvable o k) (solve-faces h fs (faces-of (p .mentioned))) (p .stands-for id (given ρ) (given-agrees ρ))
  where
  faces-of : ∀ {fs} → Mentions.Point-in (Places-of ρ) (K.Join fs) → Every (Mentions.Face-in (Places-of ρ)) fs
  faces-of (Mentions.in-faces m) = m

-- So where a type stays the same along a line, its parts do so too.
module _ {ρ : World Γ} {r : K.Interval} {k : Int Γ} where
  opaque
    functions-stay-in : ∀ {n} → Outlined ρ → Point-is ρ r k → (A : Ty (Γ ▷I) i) (B : Ty (Γ ▷I ▷ A) j) (s : n ≡ larger i j) → Unchanging (Π A B s) k → Unchanging-parts (parts A B) k
    functions-stay-in (outlined o h) p A B s = functions-stay {o = o} A B s (solve-point h p)

    pairs-stay-in : ∀ {n} → Outlined ρ → Point-is ρ r k → (A : Ty (Γ ▷I) i) (B : Ty (Γ ▷I ▷ A) j) (s : n ≡ larger i j) → Unchanging (Σ A B s) k → Unchanging-parts (parts A B) k
    pairs-stay-in (outlined o h) p A B s = pairs-stay {o = o} A B s (solve-point h p)

    paths-stay-in : Outlined ρ → Point-is ρ r k → (P : Ends (Γ ▷I) i) → Unchanging (Paths-in P) k → Unchangingₑ P k
    paths-stay-in (outlined o h) p P c = paths-stay {o = o} {r = k} P (solve-point h p) c
