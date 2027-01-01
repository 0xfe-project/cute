module Terms.TwoUniverses where

open import Equality
open import Syntax.Contexts
import Syntax.Functions as S
import Syntax.Pairs as S
open import Syntax.Universes
open import Terms.Larger

private variable
  k : Nat

-- A type in a larger universe, with the elements that it had before
upto : i ≤ k → Ty Γ i → Ty Γ k
upto same A = A
upto (next e) A = Up (upto e A)

up : {A : Ty Γ i} (e : i ≤ k) → Tm Γ A → C ≡ upto e A → Tm Γ C
up same t c = t [ id ] c
up (next e) t c = raise (up e t refl) c

down : {A : Ty Γ i} {D : Ty Γ i} (e : i ≤ k) → Tm Γ C → C ≡ upto e A → D ≡ A → Tm Γ D
down same t c d = t [ id ] trans d (sym c)
down (next e) t c d = down e (lower t c refl) refl d

upto[] : (e : i ≤ k) {A : Ty Γ i} {σ : Sub Δ Γ} → upto e A [ σ ]T ≡ upto e (A [ σ ]T)
upto[] same = refl
upto[] (next e) {A} {σ} = cong Up (upto[] e {A} {σ})
{-# REWRITE upto[] #-}

up[] : (e : i ≤ k) {A : Ty Γ i} {t : Tm Γ A} {C : Ty Γ k} {c : C ≡ upto e A} {σ : Sub Δ Γ} {X : Ty Δ k} {x : X ≡ C [ σ ]T} →
  up {A = A} e t c [ σ ] x ≡ up {A = A [ σ ]T} e (t [ σ ] refl) (trans x (cong (_[ σ ]T) c))
up[] same = refl
up[] (next e) {A} {t} {c = c} {σ} {x = x} = cong (λ u → raise {A = upto e (A [ σ ]T)} u (trans x (cong (_[ σ ]T) c))) (up[] e {A} {t} {c = refl} {σ} {x = refl})
{-# REWRITE up[] #-}

down[] : (e : i ≤ k) {A D : Ty Γ i} {C : Ty Γ k} {t : Tm Γ C} {c : C ≡ upto e A} {d : D ≡ A} {σ : Sub Δ Γ} {X : Ty Δ i} {x : X ≡ D [ σ ]T} →
  down {A = A} e t c d [ σ ] x ≡ down {A = A [ σ ]T} e (t [ σ ] refl) (cong (_[ σ ]T) c) (trans x (cong (_[ σ ]T) d))
down[] same = refl
down[] (next e) {A} {t = t} {c} {d} {σ} {x = x} = down[] e {A} {t = lower {A = upto e A} t c refl} {refl} {d} {σ} {x = x}
{-# REWRITE down[] #-}

down-up : (e : i ≤ k) {A D : Ty Γ i} {C : Ty Γ k} {t : Tm Γ A} {c c' : C ≡ upto e A} {d : D ≡ A} → down {A = A} e (up {A = A} e t c) c' d ≡ t [ id ] d
down-up same = refl
down-up (next e) = down-up e
{-# REWRITE down-up #-}

up-down : (e : i ≤ k) {A D : Ty Γ i} {C X : Ty Γ k} {t : Tm Γ C} {c : C ≡ upto e A} {d : D ≡ A} {x : X ≡ upto e D} →
  up {A = D} e (down {A = A} e t c d) x ≡ t [ id ] trans x (trans (cong (upto e) d) (sym c))
up-down same = refl
up-down (next e) {A} {t = t} {c} {refl} {x} = cong (λ u → raise {A = upto e A} u x) (up-down e {t = lower t c refl})
{-# REWRITE up-down #-}

-- A variable of a type in a larger universe, used as one of the type itself
lowered : (e : i ≤ k) {A : Ty Γ i} → Sub (Γ ▷ upto e A) (Γ ▷ A)
lowered e {A} = p , down {A = A [ p ]T} e (q {A = upto e A} refl) refl refl [ refl ]

-- Functions whose two parts can be in different universes. The type is in the larger one of the two.
Π : (A : Ty Γ i) → Ty (Γ ▷ A) j → k ≡ larger i j → Ty Γ k
Π A B s = S.Π (upto (first-fits s) A) (upto (second-fits s) (B [ lowered (first-fits s) ]T))

lam : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} → Tm (Γ ▷ A) B → C ≡ Π A B s → Tm Γ C
lam {A = A} {B} {s} t e = S.lam (up (second-fits s) (t [ lowered (first-fits s) ] refl) refl) e

app : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} → Tm Γ C → C ≡ Π A B s → (u : Tm Γ A) → D ≡ B [ ⟨ u ⟩ ]T → Tm Γ D
app {A = A} {B} {s} t e u d = down {A = B [ ⟨ u ⟩ ]T} (second-fits s) (S.app t e (up (first-fits s) u refl) refl) refl d

-- Pairs, in the same way
Σ : (A : Ty Γ i) → Ty (Γ ▷ A) j → k ≡ larger i j → Ty Γ k
Σ A B s = S.Σ (upto (first-fits s) A) (upto (second-fits s) (B [ lowered (first-fits s) ]T))

pair : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} (t : Tm Γ A) → Tm Γ (B [ ⟨ t ⟩ ]T) → C ≡ Σ A B s → Tm Γ C
pair {A = A} {B} {s} t u e = S.pair {B = upto (second-fits s) (B [ lowered (first-fits s) ]T)} (up (first-fits s) t refl) (up (second-fits s) u refl) e

part₁ : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} → Tm Γ C → C ≡ Σ A B s → D ≡ A → Tm Γ D
part₁ {A = A} {s = s} t e d = down {A = A} (first-fits s) (S.part₁ t e refl) refl d

part₂ : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} (t : Tm Γ C) (e : C ≡ Σ A B s) → D ≡ B [ ⟨ part₁ {B = B} {s} t e refl ⟩ ]T → Tm Γ D
part₂ {A = A} {B} {s} t e d = down {A = B [ ⟨ part₁ {B = B} {s} t e refl ⟩ ]T} (second-fits s) (S.part₂ t e refl) refl d

-- A function is what it gives for each element, and a pair is its two parts.
Πη : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ (Π A B s)} →
  lam {A = A} {B} {s} (app {A = A [ p ]T} {B [ p ↑ ]T} {s} (t [ p ] refl) refl (q refl) refl) refl ≡ t
Πη {A = A} {B} {s} {t} = S.Πη {A = upto (first-fits s) A} {upto (second-fits s) (B [ lowered (first-fits s) ]T)} {t}

pair-parts : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ (Σ A B s)} →
  pair {A = A} {B} {s} (part₁ {A = A} {B} {s} t refl refl) (part₂ {A = A} {B} {s} t refl refl) refl ≡ t
pair-parts {A = A} {B} {s} {t} = S.pair-parts {A = upto (first-fits s) A} {upto (second-fits s) (B [ lowered (first-fits s) ]T)} {t}

-- Where both parts are in one universe, these are the functions and pairs of the language.
one-universe : (A : Ty Γ i) (B : Ty (Γ ▷ A) i) (s : i ≡ larger i i) → Π A B s ≡ S.Π A B
one-universe {Γ = Γ} {i = i} A B s = by (first-fits s) (second-fits s) (only-same (first-fits s)) (only-same (second-fits s))
  where
  by : (e f : i ≤ i) → e ≡ same → f ≡ same → S.Π (upto e A) (upto f (B [ lowered e ]T)) ≡ S.Π A B
  by e f refl refl = refl

one-universe-pairs : (A : Ty Γ i) (B : Ty (Γ ▷ A) i) (s : i ≡ larger i i) → Σ A B s ≡ S.Σ A B
one-universe-pairs {Γ = Γ} {i = i} A B s = by (first-fits s) (second-fits s) (only-same (first-fits s)) (only-same (second-fits s))
  where
  by : (e f : i ≤ i) → e ≡ same → f ≡ same → S.Σ (upto e A) (upto f (B [ lowered e ]T)) ≡ S.Σ A B
  by e f refl refl = refl
