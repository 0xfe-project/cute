module Terms.TwoUniverses where

open import Equality
open import Syntax.Contexts
import Syntax.Functions as S
import Syntax.Pairs as S
open import Syntax.Universes
open import Syntax.Marked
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

-- A type as a part of a type in a larger universe. It is marked with the universe that it came from, so that this can be read off again.
in-larger : i ≤ k → Ty Γ i → Ty Γ k
in-larger {i = i} e A = Marked i (upto e A)

put-in : {A : Ty Γ i} (e : i ≤ k) → Tm Γ A → C ≡ in-larger e A → Tm Γ C
put-in {A = A} e t c = mark {A = upto e A} (up {A = A} e t refl) c

take-out : {A D : Ty Γ i} (e : i ≤ k) → Tm Γ C → C ≡ in-larger e A → D ≡ A → Tm Γ D
take-out {A = A} e t c d = down {A = A} e (unmark {A = upto e A} t c refl) refl d

-- A variable of a type in a larger universe is used as one of the type itself, and the other way round.
lowered : (e : i ≤ k) {A : Ty Γ i} → Sub (Γ ▷ in-larger e A) (Γ ▷ A)
lowered e {A} = p , take-out {A = A [ p ]T} e (q {A = in-larger e A} refl) refl refl [ refl ]

lifted : (e : i ≤ k) {A : Ty Γ i} → Sub (Γ ▷ A) (Γ ▷ in-larger e A)
lifted e {A} = p , put-in {A = A [ p ]T} e (q {A = A} refl) refl [ refl ]

private
  first : {A : Ty Γ i} (s : k ≡ larger i j) → Ty Γ k
  first {A = A} s = in-larger (first-fits s) A

  second : {A : Ty Γ i} (B : Ty (Γ ▷ A) j) (s : k ≡ larger i j) → Ty (Γ ▷ in-larger (first-fits s) A) k
  second B s = in-larger (second-fits s) (B [ lowered (first-fits s) ]T)

-- Functions and pairs whose two parts can be in different universes. The type is in the larger one of the two. The parts are put in this
-- universe, and functions and pairs of the language are taken there.
opaque
  Π : (A : Ty Γ i) → Ty (Γ ▷ A) j → k ≡ larger i j → Ty Γ k
  Π A B s = S.Π (first {A = A} s) (second B s)

  lam : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} → Tm (Γ ▷ A) B → C ≡ Π A B s → Tm Γ C
  lam {B = B} {s} t e = S.lam {B = second B s} (put-in (second-fits s) (t [ lowered (first-fits s) ] refl) refl) e

  app : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} → Tm Γ C → C ≡ Π A B s → (u : Tm Γ A) → D ≡ B [ ⟨ u ⟩ ]T → Tm Γ D
  app {A = A} {B} {s} t e u d = take-out {A = B [ ⟨ u ⟩ ]T} (second-fits s) (S.app {A = first {A = A} s} {B = second B s} t e (put-in (first-fits s) u refl) refl) refl d

  Π[] : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {σ : Sub Δ Γ} → Π A B s [ σ ]T ≡ Π (A [ σ ]T) (B [ σ ↑ ]T) s
  Π[] = refl
{-# REWRITE Π[] #-}

opaque
  unfolding Π

  lam[] : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {C : Ty Γ k} {t : Tm (Γ ▷ A) B} {e : C ≡ Π A B s} {σ : Sub Δ Γ} {X : Ty Δ k}
    {e' : X ≡ C [ σ ]T} → lam {A = A} {B = B} {s} t e [ σ ] e' ≡ lam (t [ σ ↑ ] refl) (trans e' (cong (_[ σ ]T) e))
  lam[] = refl

  app[] : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {C : Ty Γ k} {D : Ty Γ j} {t : Tm Γ C} {e : C ≡ Π A B s} {u : Tm Γ A} {d : D ≡ B [ ⟨ u ⟩ ]T}
    {σ : Sub Δ Γ} {X : Ty Δ j} {e' : X ≡ D [ σ ]T} →
    app {A = A} {B = B} {s} t e u d [ σ ] e' ≡
      app {A = A [ σ ]T} {B = B [ σ ↑ ]T} {s} (t [ σ ] refl) (cong (_[ σ ]T) e) (u [ σ ] refl) (trans e' (cong (_[ σ ]T) d))
  app[] = refl

  Πβ : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {C : Ty Γ k} {D : Ty Γ j} {t : Tm (Γ ▷ A) B} {e e' : C ≡ Π A B s} {u : Tm Γ A} {d : D ≡ B [ ⟨ u ⟩ ]T} →
    app {A = A} {B = B} {s} (lam {A = A} {B = B} {s} t e) e' u d ≡ t [ ⟨ u ⟩ ] d
  Πβ = refl
{-# REWRITE lam[] app[] Πβ #-}

-- A function is what it gives for each element.
opaque
  unfolding Π

  Πη : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ (Π A B s)} →
    lam {A = A} {B} {s} (app {A = A [ p ]T} {B [ p ↑ ]T} {s} (t [ p ] refl) refl (q refl) refl) refl ≡ t
  Πη {A = A} {B} {s} {t} = S.Πη {A = first {A = A} s} {second B s} {t}

opaque
  Σ : (A : Ty Γ i) → Ty (Γ ▷ A) j → k ≡ larger i j → Ty Γ k
  Σ A B s = S.Σ (first {A = A} s) (second B s)

  pair : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} (t : Tm Γ A) → Tm Γ (B [ ⟨ t ⟩ ]T) → C ≡ Σ A B s → Tm Γ C
  pair {A = A} {B} {s} t u e = S.pair {B = second B s} (put-in (first-fits s) t refl) (put-in (second-fits s) u refl) e

  part₁ : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} → Tm Γ C → C ≡ Σ A B s → D ≡ A → Tm Γ D
  part₁ {A = A} {B} {s} t e d = take-out {A = A} (first-fits s) (S.part₁ {B = second B s} t e refl) refl d

  Σ[] : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {σ : Sub Δ Γ} → Σ A B s [ σ ]T ≡ Σ (A [ σ ]T) (B [ σ ↑ ]T) s
  Σ[] = refl
{-# REWRITE Σ[] #-}

opaque
  unfolding Σ

  part₂ : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} (t : Tm Γ C) (e : C ≡ Σ A B s) → D ≡ B [ ⟨ part₁ {A = A} {B} {s} t e refl ⟩ ]T → Tm Γ D
  part₂ {A = A} {B} {s} t e d = take-out {A = B [ ⟨ part₁ {A = A} {B} {s} t e refl ⟩ ]T} (second-fits s) (S.part₂ {B = second B s} t e refl) refl d

  pair[] : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {C : Ty Γ k} {t : Tm Γ A} {u : Tm Γ (B [ ⟨ t ⟩ ]T)} {e : C ≡ Σ A B s} {σ : Sub Δ Γ} {X : Ty Δ k}
    {e' : X ≡ C [ σ ]T} → pair {A = A} {B} {s} t u e [ σ ] e' ≡ pair {A = A [ σ ]T} {B [ σ ↑ ]T} {s} (t [ σ ] refl) (u [ σ ] refl) (trans e' (cong (_[ σ ]T) e))
  pair[] = refl

  part₁[] : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {C : Ty Γ k} {D : Ty Γ i} {t : Tm Γ C} {e : C ≡ Σ A B s} {d : D ≡ A} {σ : Sub Δ Γ} {X : Ty Δ i}
    {e' : X ≡ D [ σ ]T} → part₁ {A = A} {B} {s} t e d [ σ ] e' ≡ part₁ {A = A [ σ ]T} {B [ σ ↑ ]T} {s} (t [ σ ] refl) (cong (_[ σ ]T) e) (trans e' (cong (_[ σ ]T) d))
  part₁[] = refl

  part₁-pair : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {C : Ty Γ k} {D : Ty Γ i} {t : Tm Γ A} {u : Tm Γ (B [ ⟨ t ⟩ ]T)} {e e' : C ≡ Σ A B s} {d : D ≡ A} →
    part₁ {A = A} {B} {s} (pair {A = A} {B} {s} t u e) e' d ≡ t [ id ] d
  part₁-pair = refl
{-# REWRITE pair[] part₁[] part₁-pair #-}

opaque
  unfolding Σ part₂

  part₂[] : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {C : Ty Γ k} {D : Ty Γ j} {t : Tm Γ C} {e : C ≡ Σ A B s} {d : D ≡ B [ ⟨ part₁ {A = A} {B} {s} t e refl ⟩ ]T}
    {σ : Sub Δ Γ} {X : Ty Δ j} {e' : X ≡ D [ σ ]T} →
    part₂ {A = A} {B} {s} t e d [ σ ] e' ≡ part₂ {A = A [ σ ]T} {B [ σ ↑ ]T} {s} (t [ σ ] refl) (cong (_[ σ ]T) e) (trans e' (cong (_[ σ ]T) d))
  part₂[] = refl

  part₂-pair : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {C : Ty Γ k} {D : Ty Γ j} {t : Tm Γ A} {u : Tm Γ (B [ ⟨ t ⟩ ]T)} {e e' : C ≡ Σ A B s} {d : D ≡ B [ ⟨ t ⟩ ]T} →
    part₂ {A = A} {B} {s} (pair {A = A} {B} {s} t u e) e' d ≡ u [ id ] d
  part₂-pair = refl
{-# REWRITE part₂[] part₂-pair #-}

-- A pair is its two parts.
opaque
  unfolding Σ part₂

  pair-parts : {A : Ty Γ i} {B : Ty (Γ ▷ A) j} {s : k ≡ larger i j} {t : Tm Γ (Σ A B s)} →
    pair {A = A} {B} {s} (part₁ {A = A} {B} {s} t refl refl) (part₂ {A = A} {B} {s} t refl refl) refl ≡ t
  pair-parts {A = A} {B} {s} {t} = S.pair-parts {A = first {A = A} s} {second B s} {t}
