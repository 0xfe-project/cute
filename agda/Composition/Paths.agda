module Composition.Paths where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Paths
open import Faces
open import Composition

-- A path is composed at every place, with the ends of the path as further sides at the ends of the line.
-- The type P stands for the type of paths, so that it stays short when variables are replaced.
module Paths {Γ : Con} {i : Nat} {A : Ty (Γ ▷I) i} {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)} {P : Ty Γ i} (path : P ≡ Path A x y)
    (C : Composition A) where

  at : ∀ {Δ} (σ : Sub Δ Γ) → Tm Δ (P [ σ ]T) → (k : Int Δ) → Tm Δ (A [ σ ,I k ]T)
  at σ t k = point {A = A [ σ ↑I ]T} {x [ σ ] refl} {y [ σ ] refl} t (cong (_[ σ ]T) path) k refl

  at[] : ∀ {Δ Θ} (σ : Sub Δ Γ) (t : Tm Δ (P [ σ ]T)) (k : Int Δ) (δ : Sub Θ Δ) → at σ t k [ δ ] refl ≡ at (σ ∘ δ) (t [ δ ] refl) (k [ δ ]I)
  at[] σ t k δ = refl

  at-start : ∀ {Δ} (σ : Sub Δ Γ) (t : Tm Δ (P [ σ ]T)) {k : Int Δ} (e : k ≡ start) → at σ t k ≡ x [ σ ] cong (λ k → A [ σ ,I k ]T) e
  at-start σ t refl = refl

  at-finish : ∀ {Δ} (σ : Sub Δ Γ) (t : Tm Δ (P [ σ ]T)) {k : Int Δ} (e : k ≡ finish) → at σ t k ≡ y [ σ ] cong (λ k → A [ σ ,I k ]T) e
  at-finish σ t refl = refl

  start-if : ∀ {Δ} {k : Int Δ} → opposite k ≡ finish → k ≡ start
  start-if = cong opposite

  -- What is given at the ends of a line
  module _ {Δ} (σ : Sub Δ Γ) (k : Int Δ) where
    end-start : Tm (Δ ▷F opposite k) (A [ (σ ,I k) ∘ pF ]T)
    end-start = x [ σ ∘ pF ] cong (λ k → A [ (σ ∘ pF) ,I k ]T) (start-if {k = k [ pF ]I} on-face)

    end-finish : Tm (Δ ▷F k) (A [ (σ ,I k) ∘ pF ]T)
    end-finish = y [ σ ∘ pF ] cong (λ k → A [ (σ ∘ pF) ,I k ]T) (on-face {r = k})

    ends-apart : start {Δ ▷F opposite k ▷F k [ pF ]I} ≡ finish
    ends-apart = trans (sym (cong (_[ pF ]I) (start-if {k = k [ pF ]I} on-face))) on-face

    ends : opposite k ∪ k ≡ finish → Tm Δ (A [ σ ,I k ]T)
    ends h = split {A = A [ σ ,I k ]T} {opposite k} {k} h end-start end-finish (all-equal ends-apart _ _) refl

  ends[] : ∀ {Δ Θ} (σ : Sub Δ Γ) (k : Int Δ) (h : opposite k ∪ k ≡ finish) (δ : Sub Θ Δ) → ends σ k h [ δ ] refl ≡ ends (σ ∘ δ) (k [ δ ]I) (cong (_[ δ ]I) h)
  ends[] σ k h δ = refl

  same-ends : ∀ {Δ} (σ : Sub Δ Γ) (t : Tm Δ (P [ σ ]T)) (k : Int Δ) (h : opposite k ∪ k ≡ finish) → at σ t k ≡ ends σ k h
  same-ends σ t k h = on-both {A = A [ σ ,I k ]T} {opposite k} {k} h _ _
    (trans (at-start (σ ∘ pF) (t [ pF ] refl) (start-if {k = k [ pF ]I} on-face))
      (sym (on-first {A = A [ σ ,I k ]T} {opposite k} {k} {h} {end-start σ k} {end-finish σ k} {all-equal (ends-apart σ k) _ _})))
    (trans (at-finish (σ ∘ pF) (t [ pF ] refl) on-face)
      (sym (on-second {A = A [ σ ,I k ]T} {opposite k} {k} {h} {end-start σ k} {end-finish σ k} {all-equal (ends-apart σ k) _ _})))

  -- The sides at a place k on the path, where the face of the sides or an end of the path is reached
  module Side {Δ} (σ : Sub Δ Γ) {s : Int (Δ ▷I)} (u : Tm (Δ ▷I ▷F s) (P [ σ ∘ pI ∘ pF ]T)) where
    of-side : ∀ {Ω} (ρ : Sub Ω (Δ ▷I)) → s [ ρ ]I ≡ finish → (k : Int Ω) → Tm Ω (A [ (σ ∘ pI ∘ ρ) ,I k ]T)
    of-side ρ f k = at (σ ∘ pI ∘ ρ) (u [ ρ ,F f ] refl) k

    of-side[] : ∀ {Ω Θ} (ρ : Sub Ω (Δ ▷I)) (f : s [ ρ ]I ≡ finish) (k : Int Ω) (δ : Sub Θ Ω) →
      of-side ρ f k [ δ ] refl ≡ of-side (ρ ∘ δ) (cong (_[ δ ]I) f) (k [ δ ]I)
    of-side[] ρ f k δ = refl

    module _ {Ω} (ρ : Sub Ω (Δ ▷I)) (k : Int Ω) where
      first : Tm (Ω ▷F s [ ρ ]I) (A [ ((σ ∘ pI ∘ ρ) ,I k) ∘ pF ]T)
      first = of-side (ρ ∘ pF) on-face (k [ pF ]I)

      rest : Tm (Ω ▷F opposite k ∪ k) (A [ ((σ ∘ pI ∘ ρ) ,I k) ∘ pF ]T)
      rest = ends (σ ∘ pI ∘ ρ ∘ pF) (k [ pF ]I) on-face

      agree : first [ pF ] refl ≡ rest [ second ] refl
      agree = same-ends (σ ∘ pI ∘ ρ ∘ pF ∘ pF) (u [ (ρ ∘ pF ∘ pF) ,F cong (_[ pF ]I) on-face ] refl) (k [ pF ∘ pF ]I) on-face

      -- Comparing two sides takes long, so they are only unfolded in the facts about them that follow.
      opaque
        side : s [ ρ ]I ∪ (opposite k ∪ k) ≡ finish → Tm Ω (A [ (σ ∘ pI ∘ ρ) ,I k ]T)
        side h = split {A = A [ (σ ∘ pI ∘ ρ) ,I k ]T} {s [ ρ ]I} {opposite k ∪ k} h first rest agree refl

        on-side : (h : s [ ρ ]I ∪ (opposite k ∪ k) ≡ finish) (f : s [ ρ ]I ≡ finish) → side h ≡ of-side ρ f k
        on-side h f = split-first {A = A [ (σ ∘ pI ∘ ρ) ,I k ]T} {r = s [ ρ ]I} {opposite k ∪ k} {h} {first} {rest} {agree} {refl} f

        on-ends : (h : s [ ρ ]I ∪ (opposite k ∪ k) ≡ finish) (f : opposite k ∪ k ≡ finish) → side h ≡ ends (σ ∘ pI ∘ ρ) k f
        on-ends h f = split-second {A = A [ (σ ∘ pI ∘ ρ) ,I k ]T} {r = s [ ρ ]I} {opposite k ∪ k} {h} {first} {rest} {agree} {refl} f

    opaque
      unfolding side

      side[] : ∀ {Ω Θ} (ρ : Sub Ω (Δ ▷I)) (k : Int Ω) (h : s [ ρ ]I ∪ (opposite k ∪ k) ≡ finish) (δ : Sub Θ Ω) →
        side ρ k h [ δ ] refl ≡ side (ρ ∘ δ) (k [ δ ]I) (cong (_[ δ ]I) h)
      side[] ρ k h δ = refl

  opaque
    unfolding Side.side

    -- The sides stay the same when the variables are replaced first.
    side-moved : ∀ {Δ Θ Ω} (σ : Sub Δ Γ) {s : Int (Δ ▷I)} (u : Tm (Δ ▷I ▷F s) (P [ σ ∘ pI ∘ pF ]T)) (δ : Sub Θ Δ) (ρ : Sub Ω (Θ ▷I)) (k : Int Ω)
      (h : s [ (δ ↑I) ∘ ρ ]I ∪ (opposite k ∪ k) ≡ finish) →
      Side.side σ {s} u ((δ ↑I) ∘ ρ) k h ≡ Side.side (σ ∘ δ) {s [ δ ↑I ]I} (u [ δ ↑I ↑F ] refl) ρ k h
    side-moved σ u δ ρ k h = refl

  -- The first new place is the one on the path, and the second is the one on the sides.
  module At {Δ} (σ : Sub Δ Γ) {r : Int Δ} {s : Int (Δ ▷I)} (c : s ≡ r [ pI ]I) (u : Tm (Δ ▷I ▷F s) (P [ σ ∘ pI ∘ pF ]T)) (a : Tm Δ (P [ σ ]T))
      (b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl) where
    open Side σ {s} u

    past : Sub (Δ ▷I ▷I) (Δ ▷I)
    past = (pI ∘ pI) ,I qI

    face : Int (Δ ▷I)
    face = r [ pI ]I ∪ (opposite qI ∪ qI)

    faces : Int (Δ ▷I ▷I)
    faces = s [ past ]I ∪ (opposite (qI [ pI ]I) ∪ qI [ pI ]I)

    on-line : faces ≡ face [ pI ]I
    on-line = cong (λ v → v [ past ]I ∪ (opposite (qI [ pI ]I) ∪ qI [ pI ]I)) c

    sides : Tm (Δ ▷I ▷I ▷F faces) (A [ (σ ↑I) ∘ pI ∘ pF ]T)
    sides = side (past ∘ pF) (qI [ pI ∘ pF ]I) on-face

    base : Tm (Δ ▷I) (A [ σ ↑I ]T)
    base = at (σ ∘ pI) (a [ pI ] refl) qI

    -- The base is where the sides start, at every place that is on the face.
    base-side : ∀ {Ω} (τ : Sub Ω Δ) (k : Int Ω) (f : r [ τ ]I ≡ finish) (g : s [ τ ,I start ]I ≡ finish) → at (σ ∘ τ) (a [ τ ] refl) k ≡ of-side (τ ,I start) g k
    base-side τ k f g = cong (λ v → at (σ ∘ τ) v k) (cong (λ v → v [ τ ,F f ] refl) b)

    starts : ∀ {Ω} (τ : Sub Ω Δ) → r [ τ ]I ≡ finish → s [ τ ,I start ]I ≡ finish
    starts τ f = trans (cong (_[ τ ,I start ]I) c) f

    base-is-side : ∀ {Ω} (τ : Sub Ω Δ) (k : Int Ω) (h : r [ τ ]I ∪ (opposite k ∪ k) ≡ finish) (h' : s [ τ ,I start ]I ∪ (opposite k ∪ k) ≡ finish) →
      at (σ ∘ τ) (a [ τ ] refl) k ≡ side (τ ,I start) k h'
    base-is-side τ k h h' = on-both {A = A [ (σ ∘ τ) ,I k ]T} {r [ τ ]I} {opposite k ∪ k} h _ _
        (trans (base-side (τ ∘ pF) (k [ pF ]I) on-face (starts (τ ∘ pF) on-face))
          (sym (trans (side[] (τ ,I start) k h' pF) (on-side ((τ ∘ pF) ,I start) (k [ pF ]I) (cong (_[ pF ]I) h') (starts (τ ∘ pF) on-face)))))
        (trans (same-ends (σ ∘ τ ∘ pF) (a [ τ ∘ pF ] refl) (k [ pF ]I) on-face)
          (sym (trans (side[] (τ ,I start) k h' pF) (on-ends ((τ ∘ pF) ,I start) (k [ pF ]I) (cong (_[ pF ]I) h') on-face))))

    begins : Sub (Δ ▷I ▷F face) (Δ ▷I ▷I ▷F faces)
    begins = sides-start {r = face} on-line

    begins-on-face : s [ (pI ∘ pF {r = face}) ,I start ]I ∪ (opposite (qI [ pF ]I) ∪ qI [ pF ]I) ≡ finish
    begins-on-face = cong (_[ begins ]I) on-face

    meet : base [ pF {r = face} ] refl ≡ sides [ begins ] refl
    meet = trans (at[] (σ ∘ pI) (a [ pI ] refl) qI pF) (trans (base-is-side (pI ∘ pF) (qI [ pF ]I) on-face begins-on-face)
      (sym (side[] (past ∘ pF) (qI [ pI ∘ pF ]I) on-face begins)))

    line : Tm (Δ ▷I) (A [ σ ↑I ]T)
    line = compose C (σ ↑I) {face} {faces} on-line sides base meet

    -- At an end of the path, the result is that end.
    module _ (k : Int Δ) (h : opposite k ∪ k ≡ finish) where
      ending : s [ ⟨ finish ⟩I ]I ∪ (opposite k ∪ k) ≡ finish
      ending = cong (s [ ⟨ finish ⟩I ]I ∪_) h

      end-on-sides : line [ ⟨ k ⟩I ] refl ≡ sides [ (⟨ k ⟩I ,I finish) ,F ending ] refl
      end-on-sides = finishes C (σ ↑I) {face} {faces} on-line sides base meet ⟨ k ⟩I (cong (r ∪_) h) ending

      end-of-side : sides [ (⟨ k ⟩I ,I finish) ,F ending ] refl ≡ side ⟨ finish ⟩I k ending
      end-of-side = side[] (past ∘ pF) (qI [ pI ∘ pF ]I) on-face ((⟨ k ⟩I ,I finish) ,F ending)

      at-end : line [ ⟨ k ⟩I ] refl ≡ ends σ k h
      at-end = trans end-on-sides (trans end-of-side (on-ends ⟨ finish ⟩I k ending h))

    -- Where the face is reached, the result is where the sides finish.
    module _ (f : face ≡ finish) (g : s [ pI ,I finish ]I ∪ (opposite qI ∪ qI) ≡ finish) where
      line-on-sides : line ≡ sides [ (id ,I finish) ,F g ] refl
      line-on-sides = finishes C (σ ↑I) {face} {faces} on-line sides base meet id f g

      line-of-side : sides [ (id ,I finish) ,F g ] refl ≡ side (pI ,I finish) qI g
      line-of-side = side[] (past ∘ pF) (qI [ pI ∘ pF ]I) on-face ((id ,I finish) ,F g)

      line-is-side : line ≡ side (pI ,I finish) qI g
      line-is-side = trans line-on-sides line-of-side

    composed : Tm Δ (P [ σ ]T)
    composed = along {A = A [ σ ↑I ]T} {x [ σ ] refl} {y [ σ ] refl} line (at-end start refl) (at-end finish refl) (cong (_[ σ ]T) path)

  same-along : ∀ {Δ} {σ : Sub Δ Γ} {t t' : Tm (Δ ▷I) (A [ σ ↑I ]T)} {d : t [ ⟨ start ⟩I ] refl ≡ x [ σ ] refl} {e : t [ ⟨ finish ⟩I ] refl ≡ y [ σ ] refl}
    {d' : t' [ ⟨ start ⟩I ] refl ≡ x [ σ ] refl} {e' : t' [ ⟨ finish ⟩I ] refl ≡ y [ σ ] refl} {h : P [ σ ]T ≡ Path (A [ σ ↑I ]T) (x [ σ ] refl) (y [ σ ] refl)} → t ≡ t' →
    along {A = A [ σ ↑I ]T} {x [ σ ] refl} {y [ σ ] refl} t d e h ≡ along {A = A [ σ ↑I ]T} {x [ σ ] refl} {y [ σ ] refl} t' d' e' h
  same-along refl = refl

  -- A path is given by what it is at every place.
  whole : ∀ {Δ} {Q : Ty Δ i} {B : Ty (Δ ▷I) i} {v : Tm Δ (B [ ⟨ start ⟩I ]T)} {w : Tm Δ (B [ ⟨ finish ⟩I ]T)} (h : Q ≡ Path B v w) (t : Tm Δ Q) →
    along {A = B} {v} {w} (point {A = B [ pI ↑I ]T} {v [ pI ] refl} {w [ pI ] refl} (t [ pI ] refl) (cong (_[ pI ]T) h) qI refl) refl refl h ≡ t
  whole refl t = Pathη

  module _ {Δ} {σ : Sub Δ Γ} {r : Int Δ} {s : Int (Δ ▷I)} {c : s ≡ r [ pI ]I} {u : Tm (Δ ▷I ▷F s) (P [ σ ∘ pI ∘ pF ]T)} {a : Tm Δ (P [ σ ]T)}
      {b : a [ pF {r = r} ] refl ≡ u [ sides-start c ] refl} where
    private module H = At σ {r} {s} c u a b

    module _ {Θ} (δ : Sub Θ Δ) where
      private module H' = At (σ ∘ δ) {r [ δ ]I} {s [ δ ↑I ]I} (cong (_[ δ ↑I ]I) c) (u [ δ ↑I ↑F ] refl) (a [ δ ] refl) (cong (λ v → v [ δ ↑F ] refl) b)

      on-moved : H.faces [ (δ ↑I ↑I) ∘ pF {r = H'.faces} ]I ≡ finish
      on-moved = on-face

      sides-moved : H.sides [ ((δ ↑I ↑I) ∘ pF) ,F on-moved ] refl ≡ H'.sides
      sides-moved = trans (Side.side[] σ {s} u (H.past ∘ pF) (qI [ pI ∘ pF ]I) on-face (((δ ↑I ↑I) ∘ pF) ,F on-moved))
        (side-moved σ {s} u δ (H'.past ∘ pF) (qI [ pI ∘ pF ]I) on-face)

      line-moved : H.line [ δ ↑I ] refl ≡ H'.line
      line-moved = moved C {σ ↑I} {H.face} {H.faces} {H.on-line} {H.sides} {H.base} {H.meet} (δ ↑I)
        {(σ ∘ δ) ↑I} {H'.face} {H'.faces} {H'.on-line} {H'.sides} {H'.base} {H'.meet} refl refl refl on-moved refl sides-moved refl (at[] (σ ∘ pI) (a [ pI ] refl) qI (δ ↑I))

      replaced : H.composed [ δ ] refl ≡ H'.composed
      replaced = same-along {σ = σ ∘ δ} line-moved

    module _ (f : r ≡ finish) where
      everywhere : H.face ≡ finish
      everywhere = cong (λ v → v [ pI ]I ∪ (opposite qI ∪ qI)) f

      reaches : s [ pI ,I finish ]I ≡ finish
      reaches = trans (cong (_[ pI ,I finish ]I) c) (cong (_[ pI ]I) f)

      ending : s [ pI ,I finish ]I ∪ (opposite qI ∪ qI) ≡ finish
      ending = cong (_∪ (opposite qI ∪ qI)) reaches

      line-reached : H.line ≡ at (σ ∘ pI) (u [ sides-finish c f ∘ pI ] refl) qI
      line-reached = trans (H.line-is-side everywhere ending) (Side.on-side σ {s} u (pI ,I finish) qI ending reaches)

      reached : H.composed ≡ u [ sides-finish c f ] refl
      reached = trans (same-along {σ = σ} {d' = refl} {refl} line-reached) (whole (cong (_[ σ ]T) path) (u [ sides-finish c f ] refl))

paths : {A : Ty (Γ ▷I) i} {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)} {P : Ty Γ i} → P ≡ Path A x y → Composition A → Composition P
paths {A = A} {x} {y} {P} path C = record { compose = λ σ {r} {s} → At.composed σ {r} {s}
    ; compose[] = λ {_} {_} {σ} {r} {s} {c} {u} {a} {b} → replaced {σ = σ} {r} {s} {c} {u} {a} {b}
    ; compose-reached = λ {_} {σ} {r} {s} {c} {u} {a} {b} → reached {σ = σ} {r} {s} {c} {u} {a} {b} }
  where
  open Paths {A = A} {x} {y} {P} path C
