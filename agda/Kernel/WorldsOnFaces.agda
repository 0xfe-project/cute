module Kernel.WorldsOnFaces where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Kernel.Heff hiding (Int; each)
open import Kernel.IntervalCorrect using (module Meaning)
open import Kernel.Worlds
open import Kernel.Moves using (past)
open import Kernel.SolvedFaces
import Kernel.Interval as K

-- The sides of a composition are given where a face holds. They are values in the world on this face. This world only says what they stand for. To
-- compute with them, the kernel goes to a world without faces, where the face is solved.
_▷F[_] : World Γ → (r : Int Γ) → World (Γ ▷F r)
(ρ ▷F[ r ]) n = moved pF (ρ n)

past-face : (ρ : World Γ) (r : Int Γ) → Through ρ [] (ρ ▷F[ r ]) pF
past-face ρ r = seen-from-there ρ pF

-- Values on a face are seen from every place where the face holds.
where-it-holds : {ρ : World Γ} {s : K.Substitution} {ρ' : World Δ} {σ : Sub Δ Γ} {r : Int Γ} → Through ρ s ρ' σ → (e : r [ σ ]I ≡ finish) → Through (ρ ▷F[ r ]) s ρ' (σ ,F e)
where-it-holds {σ = σ} {r} h e = further-on (pF {r = r}) {δ = _,F_ {r = r} σ e} (λ n → refl) h

under-face : {ρ : World Γ} {s : K.Substitution} {ρ' : World Δ} {σ : Sub Δ Γ} (r : Int Γ) → Through ρ s ρ' σ → Through (ρ ▷F[ r ]) s (ρ' ▷F[ r [ σ ]I ]) (σ ↑F)
under-face {ρ' = ρ'} {σ} r h = where-it-holds {r = r} (past h (past-face ρ' (r [ σ ]I))) on-face

-- So they are seen from the world where the face is solved, and what is computed there is seen from the face.
to-solution : {ρ : World Γ} {f : K.Face} (W : Where-it-holds ρ f) (e : Meaning.face (given ρ) f [ W .to-it ]I ≡ finish) → Through (ρ ▷F[ Meaning.face (given ρ) f ]) [] (W .world) (W .to-it ,F e)
to-solution W e = where-it-holds (W .seen-from) e

from-solution : {ρ : World Γ} {f : K.Face} (W : Where-it-holds ρ f) → Through (W .world) [] (ρ ▷F[ Meaning.face (given ρ) f ]) (W .from-it)
from-solution {ρ = ρ} {f} W = further-on (W .to-it) {δ = W .from-it} (W .everything) (along (sym (W .and-back)) (past-face ρ _))
  where
  along : ∀ {σ δ : Sub _ _} → σ ≡ δ → Through ρ [] (ρ ▷F[ Meaning.face (given ρ) f ]) σ → Through ρ [] (ρ ▷F[ Meaning.face (given ρ) f ]) δ
  along refl h = h
