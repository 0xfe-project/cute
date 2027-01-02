module Terms.EndsOnFaces where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Universes
open import Syntax.Paths
open import Syntax.Kan using (Unchanging)
open import Terms.Faces using (all-equal; on-both)
open import Terms.TypesEqual using (on-types)
open import Terms.SolvedFaces
open import Terms.EqualParts using (Between; between-ends; of-paths; place)
open import Terms.PartsOnFaces using (Solvable; nowhere; one; either; unchanging-first; unchanging-second)
open import Terms.CarriedPaths using (Ends; ends-of; over; left; right; _[_]ₑ; Paths-in; Unchangingₑ)

private
  module _ {A : Ty (Γ ▷I) i} {r : Int Γ} where
    under : Sub (Γ ▷I ▷F r [ pI ]I) (Γ ▷F r ▷I)
    under = ((pI ∘ pF) ,F on-face) ,I (qI [ pF ]I)

  same-left : {A : Ty (Γ ▷I) i} {s s' : Tm Γ (A [ ⟨ start ⟩I ]T)} {e e' : Tm Γ (A [ ⟨ finish ⟩I ]T)} → ends-of A s e ≡ ends-of A s' e' → s ≡ s'
  same-left {A = A} {s} {s'} e = by e refl
    where
    by : ∀ {Q} → ends-of A s _ ≡ Q → (h : over Q ≡ A) → s ≡ left Q [ id ] cong (_[ ⟨ start ⟩I ]T) (sym h)
    by refl h = refl

  same-right : {A : Ty (Γ ▷I) i} {s s' : Tm Γ (A [ ⟨ start ⟩I ]T)} {e e' : Tm Γ (A [ ⟨ finish ⟩I ]T)} → ends-of A s e ≡ ends-of A s' e' → e ≡ e'
  same-right {A = A} {e = e} h = by h refl
    where
    by : ∀ {Q} → ends-of A _ e ≡ Q → (h : over Q ≡ A) → e ≡ right Q [ id ] cong (_[ ⟨ finish ⟩I ]T) (sym h)
    by refl h = refl

  both-ends : {A : Ty (Γ ▷I) i} {s s' : Tm Γ (A [ ⟨ start ⟩I ]T)} {e e' : Tm Γ (A [ ⟨ finish ⟩I ]T)} → s ≡ s' → e ≡ e' → ends-of A s e ≡ ends-of A s' e'
  both-ends refl refl = refl

-- A type of paths with its ends is the same if it is the same on two faces that cover everything.
on-ends-of : {P Q : Ends Γ i} {r s : Int Γ} → r ∪ s ≡ finish → P [ pF {r = r} ]ₑ ≡ Q [ pF ]ₑ → P [ pF {r = s} ]ₑ ≡ Q [ pF ]ₑ → P ≡ Q
on-ends-of {Γ = Γ} {P = ends-of A s e} {ends-of A' s' e'} {r} {r'} h a b = by
  (on-types {r = r [ pI ]I} {r' [ pI ]I} (cong (_[ pI ]I) h) (cong (λ Q → over Q [ under {A = A} {r} ]T) a) (cong (λ Q → over Q [ under {A = A} {r'} ]T) b)) s' e' a b
  where
  by : ∀ {A'} → A ≡ A' → ∀ s' e' → ends-of A s e [ pF {r = r} ]ₑ ≡ ends-of A' s' e' [ pF ]ₑ → ends-of A s e [ pF {r = r'} ]ₑ ≡ ends-of A' s' e' [ pF ]ₑ → ends-of A s e ≡ ends-of A' s' e'
  by refl s' e' a b = both-ends
    (on-both {A = A [ ⟨ start ⟩I ]T} {r} {r'} h s s' (same-left {A = A [ pF ↑I ]T} a) (same-left {A = A [ pF ↑I ]T} b))
    (on-both {A = A [ ⟨ finish ⟩I ]T} {r} {r'} h e e' (same-right {A = A [ pF ↑I ]T} a) (same-right {A = A [ pF ↑I ]T} b))

unchanging-ends-both : {P : Ends (Γ ▷I) i} {r s : Int Γ} → Unchangingₑ P r → Unchangingₑ P s → Unchangingₑ P (r ∪ s)
unchanging-ends-both {P = P} {r} {s} c d = on-ends-of {r = r [ pF ∘ pI ]I} {s [ pF ∘ pI ]I} (cong (_[ pI ]I) (on-face {r = r ∪ s}))
  (cong (_[ ((pF ∘ pI ∘ pF) ,F on-face) ,I (qI [ pF ]I) ]ₑ) c) (cong (_[ ((pF ∘ pI ∘ pF) ,F on-face) ,I (qI [ pF ]I) ]ₑ) d)

ends-nowhere : {P Q : Ends Γ i} → start {Γ} ≡ finish → P ≡ Q
ends-nowhere {Γ = Γ} {i} {P = ends-of A s e} {ends-of A' s' e'} h = by (cong El (all-equal {A = U _} (cong (_[ pI ]I) h) (code A refl) (code A' refl))) s' e'
  where
  by : ∀ {A'} → A ≡ A' → ∀ s' e' → ends-of A s e ≡ ends-of A' s' e'
  by refl s' e' = both-ends (all-equal h s s') (all-equal h e e')

unchanging-ends-solved : {o : Outline} {r : Int (context o)} (P : Ends (context o ▷I) i) (S : Solved o r) →
  P [ S .replaced ↑I ]ₑ ≡ P [ (S .replaced ∘ pI) ,I start ]ₑ → Unchangingₑ P r
unchanging-ends-solved P S e = trans (cong (λ σ → P [ σ ↑I ]ₑ) (sym (S .same-way))) (trans (cong (_[ S .reaches ↑I ]ₑ) e) (cong (λ σ → P [ (σ ∘ pI) ,I start ]ₑ) (S .same-way)))

-- Where a type of paths stays the same along a line, so do the type that the paths are in and their ends.
paths-stay : {o : Outline} {r : Int (context o)} (P : Ends (context o ▷I) i) → Solvable o r → Unchanging (Paths-in P) r → Unchangingₑ P r
paths-stay P nowhere c = ends-nowhere (cong (_[ pI ]I) on-face)
paths-stay P (one (never-holds h)) c = ends-nowhere (h (pF ∘ pI) (cong (_[ pI ]I) on-face))
paths-stay {o = o} P (one (solution S)) c = unchanging-ends-solved {o = o} P S (same-ends-of (of-paths (place (without-faces (S .outline))) (cong (_[ (S .replaced ,F S .holds) ↑I ]T) c)))
  where
  same-ends-of : {A A' : Ty (Γ ▷I) i} {s : Tm Γ (A [ ⟨ start ⟩I ]T)} {e : Tm Γ (A [ ⟨ finish ⟩I ]T)} {s' : Tm Γ (A' [ ⟨ start ⟩I ]T)} {e' : Tm Γ (A' [ ⟨ finish ⟩I ]T)} →
    between-ends A s e ≡ between-ends A' s' e' → ends-of A s e ≡ ends-of A' s' e'
  same-ends-of refl = refl
paths-stay {o = o} P (either {r} {r'} v w) c = unchanging-ends-both {P = P} {r} {r'}
  (paths-stay {o = o} P v (unchanging-first {A = Paths-in P} {r} {r'} c)) (paths-stay {o = o} P w (unchanging-second {A = Paths-in P} {r} {r'} c))
