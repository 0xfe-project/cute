module Kernel.SolvedFaces where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Universes
open import Terms.Faces using (all-equal)
open import Terms.SolvedFaces
open import Terms.EqualParts using (Faceless)
open import Kernel.Heff hiding (Int; each)
open import Kernel.IntervalCorrect
open import Kernel.Mentioned
open import Kernel.Worlds
import Kernel.Interval as K

-- A face of the kernel is a list of literals. If each of its variables stands for a variable of the context, or for one of the ends, the
-- face can be solved.
data Each-simple (o : Outline) (at : Nat → Int (context o)) : K.Face → Set where
  [] : Each-simple o at []
  _∷_ : ∀ {l f} → Simple o (at (K.levelOf l)) → Each-simple o at f → Each-simple o at (l ∷ f)

face-moved : (at : Nat → Int Γ) (σ : Sub Δ Γ) (f : K.Face) → Meaning.face at f [ σ ]I ≡ Meaning.face (λ n → at n [ σ ]I) f
face-moved at σ [] = refl
face-moved at σ (l ∷ f) = cong₂ _∩_ (literal-moved (l % 2 == 1)) (face-moved at σ f)
  where
  literal-moved : ∀ b → (if b then at (K.levelOf l) else opposite (at (K.levelOf l))) [ σ ]I ≡ (if b then at (K.levelOf l) [ σ ]I else opposite (at (K.levelOf l) [ σ ]I))
  literal-moved True = refl
  literal-moved False = refl

private variable
  o o' : Outline

simple-moved : {at : Nat → Int (context o)} {f : K.Face} (σ : Sub (context o') (context o)) → Keeps-simple {o'} {o} σ → Each-simple o at f → Each-simple o' (λ n → at n [ σ ]I) f
simple-moved σ k [] = []
simple-moved {o} {o'} σ k (v ∷ vs) = k v ∷ simple-moved {o} {o'} σ k vs

private
  solution-of : {r s : Int (context o)} → r ≡ s → Solution o r → Solution o s
  solution-of {o} e S = carry₀ (λ r _ → Solution o r) S e

solve-literal : (at : Nat → Int (context o)) (l : K.Literal) → Simple o (at (K.levelOf l)) → Solution o (Meaning.literal at l)
solve-literal at l v with l % 2 == 1
... | True = solve-place v finishing
... | False = solve-place v starting

solve-face : (at : Nat → Int (context o)) (f : K.Face) → Each-simple o at f → Solution o (Meaning.face at f)
solve-face at [] vs = solution (everywhere refl)
solve-face {o} at (l ∷ f) (v ∷ vs) = solve-both {s = Meaning.face at f} (solve-literal at l v) λ {o'} σ k →
  solution-of (sym (face-moved at σ f)) (solve-face (λ n → at n [ σ ]I) f (simple-moved {o} {o'} σ k vs))

-- Two types are equal where a point is at the finish, if they are equal in the context of the solution of each of its faces. The kernel only looks
-- at the faces that are consistent. The others never hold.
data On-each (P : K.Face → Prop) : List K.Face → Prop where
  [] : On-each P []
  _∷_ : ∀ {f fs} → P f → On-each P fs → On-each P (f ∷ fs)

module _ {Γ : Con} (at : Nat → Int Γ) where
  open Meaning at

  types-on-faces : {A B : Ty Γ i} (fs : List K.Face) → On-each (λ f → A [ pF {r = face f} ]T ≡ B [ pF ]T) fs → A [ pF {r = faces fs} ]T ≡ B [ pF ]T
  types-on-faces {A = A} {B} [] [] = types-nowhere {A = A} {B}
  types-on-faces {A = A} {B} (f ∷ fs) (e ∷ es) = types-on-either {A = A} {B} {face f} {faces fs} e (types-on-faces {A = A} {B} fs es)

  types-on-solutions : {A B : Ty Γ i} (r : K.Interval) → On-each (λ f → A [ pF {r = face f} ]T ≡ B [ pF ]T) (K.solutions r) → A [ pF {r = point r} ]T ≡ B [ pF ]T
  types-on-solutions {A = A} {B} (K.Join fs) es = types-on-faces {A = A} {B} fs (all fs es)
    where
    Equal-on : K.Face → Prop
    Equal-on f = A [ pF {r = face f} ]T ≡ B [ pF ]T
    all : ∀ fs → On-each Equal-on (list-keepIf K.consistent fs) → On-each Equal-on fs
    all [] es = []
    all (f ∷ fs) es with answer (K.consistent f)
    ... | yes c = by (if-yes c) es
      where
      by : ∀ {gs} → gs ≡ f ∷ list-keepIf K.consistent fs → On-each Equal-on gs → On-each Equal-on (f ∷ fs)
      by refl (e ∷ es) = e ∷ all fs es
    ... | no c = cong El (all-equal {A = U _} never (code (A [ pF ]T) refl) (code (B [ pF ]T) refl)) ∷ all fs (by (if-no c) es)
      where
      never : start ≡ finish
      never = consistent-right (λ n → at n [ pF {r = face f} ]I) f c (trans (sym (face-moved at pF f)) on-face)
      by : ∀ {gs hs} → gs ≡ hs → On-each Equal-on gs → On-each Equal-on hs
      by refl es = es

-- A world whose context is made from places and variables, and where each place that a variable of the kernel stands for is simple
data Outlined : {Γ : Con} → World Γ → Set where
  outlined : ∀ o {ρ : World (context o)} → (∀ n {r} → ρ n ≡ place r → Simple o r) → Outlined ρ

outlined-faceless : {ρ : World Γ} → Outlined ρ → Faceless Γ
outlined-faceless (outlined o h) = without-faces o

private
  nothing-at : {r : Int Γ} {P : Set} → nothing ≡ place r → P
  nothing-at ()

  simple-by : {r s : Int (context o)} → r ≡ s → Simple o r → Simple o s
  simple-by {o} e h = carry₀ (λ r _ → Simple o r) h e

  simple-after : {Γ' : Con} {ρ : World Γ'} (σ : Sub (context o') Γ') (n : Nat) → (∀ {r} → ρ n ≡ place r → Simple o' (r [ σ ]I)) →
    ∀ {x} → ρ n ≡ x → ∀ {r} → moved σ x ≡ place r → Simple o' r
  simple-after {o'} σ n h {place s} e e' = simple-by {o'} (same-place e') (h e)
  simple-after σ n h {nothing} e e' = nothing-at e'
  simple-after σ n h {element A t} e ()

outlined-nothing : Outlined {◇} (λ _ → nothing)
outlined-nothing = outlined none λ n ()

outlined-element : {ρ : World Γ} → Outlined ρ → ∀ l (A : Ty Γ i) → Outlined (ρ ▷[ l ] A)
outlined-element (outlined o {ρ} h) l A = outlined (o ▷element A) by
  where
  by : ∀ n {r} → (ρ ▷[ l ] A) n ≡ place r → Simple (o ▷element A) r
  by n e with l == n
  by n () | True
  ... | False = simple-after {o ▷element A} {ρ = ρ} p n (λ k → past-element-simple A (h n k)) refl e

outlined-place : {ρ : World Γ} → Outlined ρ → ∀ l → Outlined (ρ ▷I[ l ])
outlined-place (outlined o {ρ} h) l = outlined (o ▷place) by
  where
  by : ∀ n {r} → (ρ ▷I[ l ]) n ≡ place r → Simple (o ▷place) r
  by n e with l == n
  ... | True = simple-by {o ▷place} (same-place e) (variable-at latest)
  ... | False = simple-after {o ▷place} {ρ = ρ} pI n (λ k → past-place-simple (h n k)) refl e

-- A face only depends on the variables that it mentions.
face-given : {ρ : World Γ} (σ : Sub Δ Γ) (at : Nat → Int Δ) → Agrees ρ σ at → ∀ {f} → Mentions.Face-in (Places-of ρ) f → Meaning.face at f ≡ Meaning.face (given ρ) f [ σ ]I
face-given σ at a [] = refl
face-given {ρ = ρ} σ at a {l ∷ f} (h ∷ hs) = cong₂ _∩_ (literal-given (l % 2 == 1)) (face-given σ at a hs)
  where
  variable-given : ∀ {n} → Placed (ρ n) → at n ≡ given ρ n [ σ ]I
  variable-given {n} h = by (ρ n) refl h
    where
    by : ∀ x → ρ n ≡ x → Placed x → at n ≡ given ρ n [ σ ]I
    by (place r) e placed = trans (a n e) (cong (_[ σ ]I) (sym (given-agrees ρ n e)))
  literal-given : ∀ b → (if b then at (K.levelOf l) else opposite (at (K.levelOf l))) ≡ (if b then given ρ (K.levelOf l) else opposite (given ρ (K.levelOf l))) [ σ ]I
  literal-given True = variable-given h
  literal-given False = cong opposite (variable-given h)

-- The world where a face holds: everything is as in the world before, with the places that the face determines.
record Where-it-holds (ρ : World Γ) (f : K.Face) : Set where
  field
    {inner} : Con
    world : World inner
    to-it : Sub inner Γ
    from-it : Sub (Γ ▷F Meaning.face (given ρ) f) inner
    and-back : to-it ∘ from-it ≡ pF
    seen-from : Through ρ [] world to-it
    face-holds : Face-is world f finish
    everything : ∀ n → world n ≡ moved to-it (ρ n)
    made-of : Outlined world
open Where-it-holds public

data Solved-world (ρ : World Γ) (f : K.Face) : Set where
  holds-in : Where-it-holds ρ f → Solved-world ρ f
  holds-nowhere : Never-holds (Meaning.face (given ρ) f) → Solved-world ρ f

each-simple : {ρ : World (context o)} → (∀ n {r} → ρ n ≡ place r → Simple o r) → ∀ f → Mentions.Face-in (Places-of ρ) f → Each-simple o (given ρ) f
each-simple h [] m = []
each-simple {o} {ρ} h (l ∷ f) m = at-variable (ρ (K.levelOf l)) refl (first-of m) ∷ each-simple h f (rest-of m)
  where
  at-variable : ∀ x → ρ (K.levelOf l) ≡ x → Placed x → Simple o (given ρ (K.levelOf l))
  at-variable (place r) e p = simple-by {o} (sym (given-agrees ρ _ e)) (h _ e)

solve-world : {ρ : World Γ} → Outlined ρ → ∀ {f} → Mentions.Face-in (Places-of ρ) f → Solved-world ρ f
solve-world (outlined o {ρ} h) {f} m = by (solve-face (given ρ) f (each-simple h f m))
  where
  by : Solution o (Meaning.face (given ρ) f) → Solved-world ρ f
  by (never-holds n) = holds-nowhere n
  by (solution (solved o' σ β e k keeps)) = holds-in record
    { world = λ n → moved σ (ρ n)
    ; to-it = σ
    ; from-it = β
    ; and-back = e
    ; seen-from = record { puts = puts-nothing λ n → still-placed ; places = λ δ at a n e → a n (cong (moved σ) e) ; elements = λ n e → cong (moved σ) e }
    ; face-holds = record { stands-for = λ δ at a → trans (face-given {ρ = ρ} (σ ∘ δ) at (λ n e → a n (cong (moved σ) e)) m) (cong (_[ δ ]I) k) }
    ; everything = λ n → refl
    ; made-of = outlined o' λ n → simple-after {o'} {ρ = ρ} σ n (λ k → keeps (h n k)) refl
    }
