module Terms.SolvedFaces where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Universes
open import Syntax.Kan using (Unchanging)
open import Terms.Faces using (all-equal)
open import Terms.PlaceLaws using (left; right)
open import Terms.TypesEqual using (on-types)
open import Terms.EqualParts using (Faceless; no-variables; place; variable-of)

private variable
  r s : Int Γ

-- Equal types have equal parts only in contexts without faces. So what holds on a face is not said in a context with this face. A face only
-- says which variables are at the start and which are at the finish. They are replaced by these ends, and this gives a context without
-- faces again.

-- How a context is made from places and variables
data Outline : Set
context : Outline → Con

infixl 5 _▷place _▷element_

data Outline where
  none : Outline
  _▷place : Outline → Outline
  _▷element_ : (o : Outline) {i : Nat} → Ty (context o) i → Outline

context none = ◇
context (o ▷place) = context o ▷I
context (o ▷element A) = context o ▷ A

without-faces : ∀ o → Faceless (context o)
without-faces none = no-variables
without-faces (o ▷place) = place (without-faces o)
without-faces (o ▷element A) = variable-of (without-faces o) A

private variable
  o o' : Outline

-- A place that is a variable of its context
data Variable : (o : Outline) → Int (context o) → Set where
  latest : Variable (o ▷place) qI
  past-place : {r : Int (context o)} → Variable o r → Variable (o ▷place) (r [ pI ]I)
  past-element : {r : Int (context o)} → Variable o r → (A : Ty (context o) i) → Variable (o ▷element A) (r [ p ]I)

-- A place that is a variable or one of the two ends
data Simple (o : Outline) : Int (context o) → Set where
  at-start : Simple o start
  at-finish : Simple o finish
  variable-at : {r : Int (context o)} → Variable o r → Simple o r

past-place-simple : {r : Int (context o)} → Simple o r → Simple (o ▷place) (r [ pI ]I)
past-place-simple at-start = at-start
past-place-simple at-finish = at-finish
past-place-simple (variable-at v) = variable-at (past-place v)

past-element-simple : {r : Int (context o)} (A : Ty (context o) i) → Simple o r → Simple (o ▷element A) (r [ p ]I)
past-element-simple A at-start = at-start
past-element-simple A at-finish = at-finish
past-element-simple A (variable-at v) = variable-at (past-element v A)

Keeps-simple : Sub (context o') (context o) → Set
Keeps-simple {o'} {o} σ = ∀ {s} → Simple o s → Simple o' (s [ σ ]I)

-- A context that stands for the one with the face r. The way from the face to this context and back changes nothing.
record Solved (o : Outline) (r : Int (context o)) : Set where
  constructor solved
  field
    outline : Outline
    replaced : Sub (context outline) (context o)
    reaches : Sub (context o ▷F r) (context outline)
    same-way : replaced ∘ reaches ≡ pF
    holds : r [ replaced ]I ≡ finish
    keeps-simple : Keeps-simple {outline} {o} replaced
open Solved public

data End : Set where
  starting finishing : End

infix 7 _is-at_

-- Where a place is at one of the ends
_is-at_ : Int Γ → End → Int Γ
r is-at starting = opposite r
r is-at finishing = r

end : End → Int Γ
end starting = start
end finishing = finish

end-moved : (e : End) (σ : Sub Δ Γ) → end e [ σ ]I ≡ end e
end-moved starting σ = refl
end-moved finishing σ = refl

at-its-end : (e : End) {σ : Sub Δ Γ} → (r is-at e) [ σ ]I ≡ finish → r [ σ ]I ≡ end e
at-its-end starting h = cong opposite h
at-its-end finishing h = h

end-simple : (e : End) → Simple o (end e)
end-simple starting = at-start
end-simple finishing = at-finish

is-at-moved : (e : End) (r : Int Γ) (σ : Sub Δ Γ) → (r is-at e) [ σ ]I ≡ (r [ σ ]I) is-at e
is-at-moved starting r σ = refl
is-at-moved finishing r σ = refl

end-is-at : (e : End) → end {Γ} e is-at e ≡ finish
end-is-at starting = refl
end-is-at finishing = refl

private
  over-place : {σ δ : Sub Δ (Γ ▷I)} → pI ∘ σ ≡ pI ∘ δ → qI [ σ ]I ≡ qI [ δ ]I → σ ≡ δ
  over-place {σ = σ} {δ} e h = by e h
    where
    by : ∀ {τ k} → pI ∘ σ ≡ τ → qI [ σ ]I ≡ k → σ ≡ τ ,I k
    by refl refl = refl

  over-element : {A : Ty Γ i} (σ : Sub Δ Γ) (τ : Sub Θ Δ) (δ : Sub Θ (Γ ▷ A)) → (h : σ ∘ τ ≡ p ∘ δ) →
    (σ ↑) ∘ (_,_[_] {A = A [ σ ]T} τ (q {A = A} refl [ δ ] cong (A [_]T) h) refl) ≡ δ
  over-element {A = A} σ τ δ h = by h
    where
    by : ∀ {ν} (e : ν ≡ p ∘ δ) → _,_[_] {A = A} ν (q {A = A} refl [ δ ] cong (A [_]T) e) refl ≡ δ
    by refl = refl

-- A variable is replaced by one of the ends.
solve-variable : {r : Int (context o)} → Variable o r → (e : End) → Solved o (r is-at e)
solve-variable (latest {o}) e = solved o ⟨ end e ⟩I (pI ∘ pF) (over-place refl (trans (end-moved e (pI ∘ pF)) (sym (at-its-end {r = qI} e {pF {r = qI is-at e}} on-face))))
  (trans (is-at-moved e qI ⟨ end e ⟩I) (end-is-at e)) keeps
  where
  keeps : Keeps-simple {o} {o ▷place} ⟨ end e ⟩I
  keeps at-start = at-start
  keeps at-finish = at-finish
  keeps (variable-at latest) = end-simple e
  keeps (variable-at (past-place v)) = variable-at v
solve-variable (past-place {o} {r} v) e with solve-variable v e
... | solved o' σ β h f k = solved (o' ▷place) (σ ↑I) ((β ∘ below) ,I (qI [ pF ]I)) (over-place (cong (_∘ below) h) refl)
  (trans (is-at-moved e (r [ pI ]I) (σ ↑I)) (trans (sym (is-at-moved e r (σ ∘ pI))) (cong (_[ pI ]I) f))) keeps
  where
  below : Sub (context o ▷I ▷F (r [ pI ]I is-at e)) (context o ▷F r is-at e)
  below = (pI ∘ pF) ,F trans (is-at-moved e r (pI ∘ pF)) (trans (sym (is-at-moved e (r [ pI ]I) pF)) on-face)
  keeps : Keeps-simple {o' ▷place} {o ▷place} (σ ↑I)
  keeps at-start = at-start
  keeps at-finish = at-finish
  keeps (variable-at latest) = variable-at latest
  keeps (variable-at (past-place w)) = past-place-simple (k (variable-at w))
solve-variable (past-element {o} {r = r} v A) e with solve-variable v e
... | solved o' σ β h f k = solved (o' ▷element A [ σ ]T) (σ ↑)
  (_,_[_] {A = A [ σ ]T} (β ∘ below) (q {A = A} refl [ pF ] cong (A [_]T) (cong (_∘ below) h)) refl) (over-element {A = A} σ (β ∘ below) pF (cong (_∘ below) h))
  (trans (is-at-moved e (r [ p ]I) (σ ↑)) (trans (sym (is-at-moved e r (σ ∘ p))) (cong (_[ p ]I) f))) keeps
  where
  below : Sub (context o ▷ A ▷F (r [ p ]I is-at e)) (context o ▷F r is-at e)
  below = (p ∘ pF) ,F trans (is-at-moved e r (p ∘ pF)) (trans (sym (is-at-moved e (r [ p ]I) pF)) on-face)
  keeps : Keeps-simple {o' ▷element A [ σ ]T} {o ▷element A} (σ ↑)
  keeps at-start = at-start
  keeps at-finish = at-finish
  keeps (variable-at (past-element w _)) = past-element-simple (A [ σ ]T) (k (variable-at w))

-- Where a face never holds, the start would be the finish.
Never-holds : Int Γ → Prop
Never-holds {Γ} r = ∀ {Δ} (σ : Sub Δ Γ) → r [ σ ]I ≡ finish → start {Δ} ≡ finish

data Solution (o : Outline) (r : Int (context o)) : Set where
  solution : Solved o r → Solution o r
  never-holds : Never-holds r → Solution o r

everywhere : {r : Int (context o)} → r ≡ finish → Solved o r
everywhere {o} f = solved o id pF refl f λ k → k

solve-place : {r : Int (context o)} → Simple o r → (e : End) → Solution o (r is-at e)
solve-place at-start starting = solution (everywhere refl)
solve-place at-start finishing = never-holds λ σ h → h
solve-place at-finish starting = never-holds λ σ h → h
solve-place at-finish finishing = solution (everywhere refl)
solve-place (variable-at v) e = solution (solve-variable v e)

-- Two faces at the same time: the second one is solved after the first.
solve-both : {r s : Int (context o)} → Solution o r → (∀ {o'} (σ : Sub (context o') (context o)) → Keeps-simple {o'} {o} σ → Solution o' (s [ σ ]I)) → Solution o (r ∩ s)
solve-both {r = r} {s} (never-holds h) k = never-holds λ σ f → h σ (left {r = r [ σ ]I} {s [ σ ]I} f)
solve-both {o} {r} {s} (solution (solved o' σ β h f m)) k = by (k σ m)
  where
  by : Solution o' (s [ σ ]I) → Solution o (r ∩ s)
  by (never-holds n) = never-holds λ τ g → n (β ∘ (τ ,F left {r = r [ τ ]I} {s [ τ ]I} g))
    (trans (cong (λ ν → s [ ν ∘ (τ ,F left {r = r [ τ ]I} {s [ τ ]I} g) ]I) h) (right {r = r [ τ ]I} {s [ τ ]I} g))
  by (solution (solved o'' δ ζ h' f' m')) = solution (solved o'' (σ ∘ δ) (ζ ∘ inner) (trans (cong (λ τ → σ ∘ (τ ∘ inner)) h') below)
    (trans (cong (λ k → k [ δ ]I ∩ s [ σ ∘ δ ]I) f) f') λ k → m' (m k))
    where
    first-face : Sub (context o ▷F r ∩ s) (context o ▷F r)
    first-face = pF ,F left {r = r [ pF ]I} {s [ pF ]I} on-face
    below : σ ∘ (β ∘ first-face) ≡ pF
    below = cong (_∘ first-face) h
    inner : Sub (context o ▷F r ∩ s) (context o' ▷F s [ σ ]I)
    inner = (β ∘ first-face) ,F trans (cong (s [_]I) below) (right {r = r [ pF ]I} {s [ pF ]I} on-face)

-- Types that are equal in the context of each solution are equal on the face.
Equal-where-solved : {r : Int (context o)} → Ty (context o) i → Ty (context o) i → Solution o r → Prop
Equal-where-solved A B (solution S) = A [ S .replaced ]T ≡ B [ S .replaced ]T
Equal-where-solved A B (never-holds h) = start {◇} ≡ start

types-solved : {r : Int (context o)} (A B : Ty (context o) i) (S : Solution o r) → Equal-where-solved A B S → A [ pF {r = r} ]T ≡ B [ pF ]T
types-solved A B (solution S) e = trans (cong (A [_]T) (sym (S .same-way))) (trans (cong (_[ S .reaches ]T) e) (cong (B [_]T) (S .same-way)))
types-solved A B (never-holds h) e = cong El (all-equal {A = U _} (h pF on-face) (code (A [ pF ]T) refl) (code (B [ pF ]T) refl))

-- Equal types on one of two faces, and on the other, are equal where one of the two holds.
types-on-either : {A B : Ty Γ i} {r s : Int Γ} → A [ pF {r = r} ]T ≡ B [ pF ]T → A [ pF {r = s} ]T ≡ B [ pF ]T → A [ pF {r = r ∪ s} ]T ≡ B [ pF ]T
types-on-either {r = r} {s} a b = on-types {r = r [ pF ]I} {s [ pF ]I} on-face (cong (_[ second {r = r ∪ s} {r} ]T) a) (cong (_[ second {r = r ∪ s} {s} ]T) b)

types-nowhere : {A B : Ty Γ i} → A [ pF {r = start} ]T ≡ B [ pF ]T
types-nowhere {A = A} {B} = cong El (all-equal {A = U _} on-face (code (A [ pF ]T) refl) (code (B [ pF ]T) refl))

-- The same for lines of types: a line stays the same on a face if it does so in the context of its solution.
unchanging-solved : {r : Int (context o)} (A : Ty (context o ▷I) i) (S : Solved o r) →
  A [ S .replaced ↑I ]T ≡ A [ (S .replaced ∘ pI) ,I start ]T → Unchanging A r
unchanging-solved A S e = trans (cong (λ σ → A [ σ ↑I ]T) (sym (S .same-way))) (trans (cong (_[ S .reaches ↑I ]T) e) (cong (λ σ → A [ (σ ∘ pI) ,I start ]T) (S .same-way)))
