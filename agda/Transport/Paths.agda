module Transport.Paths where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Paths
open import Faces
open import Composition using (Composition)
open import Composition.Paths using (module Paths)
open import Transport
open import Transport.Compositions

-- A path is carried at every place, as a composition along the line. Its sides are the ends of the path, which change
-- along the line, and the path itself where the line is constant. The type P stands for the type of paths.
module Carry {Γ : Con} {i : Nat} {A : Ty (Γ ▷I) i} {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)} {P : Ty Γ i} (path : P ≡ Path A x y)
    (C : Composition A) (T : Transport A) where
  open Paths {A = A} {x} {y} {P} path C using (at; at[]; ends; ends[]; same-ends; start-if; same-along; whole)

  -- A line of variables together with a place that does not change
  with-place : ∀ {Δ} {σ : Sub (Δ ▷I) Γ} {r : Int Δ} → Still σ r → (k : Int Δ) → Still (σ ,I (k [ pI ]I)) r
  with-place nowhere k = nowhere
  with-place (on c) k = on (cong (_,I (k [ pF ∘ pI ]I)) c)
  with-place (either h h') k = either (with-place h k) (with-place h' k)

  same-end : ∀ {Δ} {σ σ' : Sub Δ Γ} (k : Int Δ) (h : opposite k ∪ k ≡ finish) → σ ≡ σ' → (e : A [ σ' ,I k ]T ≡ A [ σ ,I k ]T) → ends σ k h [ id ] e ≡ ends σ' k h
  same-end k h refl e = refl

  module Along-line {Δ} (σ : Sub (Δ ▷I) Γ) (r : Int Δ) (h : Still σ r) (t : Tm Δ (P [ σ ∘ ⟨ start ⟩I ]T)) where

    -- The path carried up to the place l of the line
    until : ∀ {Θ} (δ : Sub Θ Δ) (l k : Int Θ) → Sub (Θ ▷I) (Γ ▷I)
    until δ l k = (σ ∘ ((δ ∘ pI) ,I (l [ pI ]I ∩ qI))) ,I (k [ pI ]I)

    until-still : ∀ {Θ} (δ : Sub Θ Δ) (l k : Int Θ) → Still (until δ l k) (r [ δ ]I ∪ opposite l)
    until-still δ l k = either (with-place (still-at h δ (l [ pI ]I ∩ qI)) k) (with-place (still-where {σ = σ} δ (l [ pI ]I ∩ qI) {start} {opposite l}
      (cong (λ l → l [ pI ]I ∩ qI) (start-if {k = l [ pF ]I} on-face))) k)

    fill : ∀ {Θ} (δ : Sub Θ Δ) (l k : Int Θ) → Tm Θ (A [ (σ ∘ (δ ,I l)) ,I k ]T)
    fill δ l k = transport T (until δ l k) (r [ δ ]I ∪ opposite l) (until-still δ l k) (at (σ ∘ (δ ,I start)) (t [ δ ] refl) k)

    fill[] : ∀ {Θ Ω} (δ : Sub Θ Δ) (l k : Int Θ) (τ : Sub Ω Θ) → fill δ l k [ τ ] refl ≡ fill (δ ∘ τ) (l [ τ ]I) (k [ τ ]I)
    fill[] δ l k τ = transport[] T (until δ l k) (r [ δ ]I ∪ opposite l) (until-still δ l k) (at (σ ∘ (δ ,I start)) (t [ δ ] refl) k) τ

    fill-start : ∀ {Θ} (δ : Sub Θ Δ) (k : Int Θ) → fill δ start k ≡ at (σ ∘ (δ ,I start)) (t [ δ ] refl) k
    fill-start δ k = transport-reached T (until δ start k) finish (until-still δ start k) (at (σ ∘ (δ ,I start)) (t [ δ ] refl) k) refl refl refl

    fill-stays : ∀ {Θ} (δ : Sub Θ Δ) (l k : Int Θ) → r [ δ ]I ≡ finish → Constant (σ ∘ (δ ↑I)) → (e : A [ (σ ∘ (δ ,I l)) ,I k ]T ≡ A [ (σ ∘ (δ ,I start)) ,I k ]T) →
      fill δ l k ≡ at (σ ∘ (δ ,I start)) (t [ δ ] refl) k [ id ] e
    fill-stays δ l k f c e = transport-reached T (until δ l k) (r [ δ ]I ∪ opposite l) (until-still δ l k) (at (σ ∘ (δ ,I start)) (t [ δ ] refl) k)
      (cong (_∪ opposite l) f) (cong (_,I (k [ pI ]I)) (constant-at {σ = σ ∘ (δ ↑I)} c id (l [ pI ]I ∩ qI))) e

    -- Where the line is constant, the carried path has the ends that it should have.
    fill-ends : ∀ {Θ} (δ : Sub Θ Δ) (l k : Int Θ) → r [ δ ]I ≡ finish → (g : opposite k ∪ k ≡ finish) → fill δ l k ≡ ends (σ ∘ (δ ,I l)) k g
    fill-ends {Θ} δ l k f g = by-parts h δ f (fill δ l k) (ends (σ ∘ (δ ,I l)) k g) part
      where
      part : ∀ {Ξ} (τ : Sub Ξ Θ) → Constant (σ ∘ ((δ ∘ τ) ↑I)) → fill δ l k [ τ ] refl ≡ ends (σ ∘ (δ ,I l)) k g [ τ ] refl
      part τ c = trans (fill[] δ l k τ) (trans (fill-stays (δ ∘ τ) (l [ τ ]I) (k [ τ ]I) (cong (_[ τ ]I) f) c same-type)
          (trans (cong (λ v → v [ id ] same-type) (same-ends (σ ∘ (δ ,I start) ∘ τ) (t [ δ ∘ τ ] refl) (k [ τ ]I) (cong (_[ τ ]I) g)))
            (same-end (k [ τ ]I) (cong (_[ τ ]I) g) (sym same) same-type)))
        where
        same : σ ∘ ((δ ∘ τ) ,I (l [ τ ]I)) ≡ σ ∘ ((δ ∘ τ) ,I start)
        same = constant-places {σ = σ ∘ ((δ ∘ τ) ↑I)} c id (l [ τ ]I) start
        same-type : A [ (σ ∘ ((δ ∘ τ) ,I (l [ τ ]I))) ,I (k [ τ ]I) ]T ≡ A [ (σ ∘ ((δ ∘ τ) ,I start)) ,I (k [ τ ]I) ]T
        same-type = cong (λ σ → A [ σ ,I (k [ τ ]I) ]T) same

    -- The sides at the place l of the line and the place k of the path
    module _ {Θ} (δ : Sub Θ Δ) (l k : Int Θ) where
      agree : fill (δ ∘ pF) (l [ pF ]I) (k [ pF ]I) [ pF ] refl ≡ ends (σ ∘ (δ ,I l) ∘ pF) (k [ pF ]I) on-face [ second {r = r [ δ ]I} {opposite k ∪ k} ] refl
      agree = trans (fill[] (δ ∘ pF) (l [ pF ]I) (k [ pF ]I) pF)
        (fill-ends (δ ∘ pF ∘ pF) (l [ pF ∘ pF ]I) (k [ pF ∘ pF ]I) (cong (_[ pF ]I) on-face) on-face)

      opaque
        side : r [ δ ]I ∪ (opposite k ∪ k) ≡ finish → Tm Θ (A [ (σ ∘ (δ ,I l)) ,I k ]T)
        side g = split {A = A [ (σ ∘ (δ ,I l)) ,I k ]T} {r [ δ ]I} {opposite k ∪ k} g
          (fill (δ ∘ pF) (l [ pF ]I) (k [ pF ]I)) (ends (σ ∘ (δ ,I l) ∘ pF) (k [ pF ]I) on-face) agree refl

        on-fill : (g : r [ δ ]I ∪ (opposite k ∪ k) ≡ finish) → r [ δ ]I ≡ finish → side g ≡ fill δ l k
        on-fill g f = trans (split-first {A = A [ (σ ∘ (δ ,I l)) ,I k ]T} {r = r [ δ ]I} {opposite k ∪ k} {g}
          {fill (δ ∘ pF) (l [ pF ]I) (k [ pF ]I)} {ends (σ ∘ (δ ,I l) ∘ pF) (k [ pF ]I) on-face} {agree} {refl} f)
          (fill[] (δ ∘ pF) (l [ pF ]I) (k [ pF ]I) (id ,F f))

        on-ends : (g : r [ δ ]I ∪ (opposite k ∪ k) ≡ finish) (f : opposite k ∪ k ≡ finish) → side g ≡ ends (σ ∘ (δ ,I l)) k f
        on-ends g f = split-second {A = A [ (σ ∘ (δ ,I l)) ,I k ]T} {r = r [ δ ]I} {opposite k ∪ k} {g}
          {fill (δ ∘ pF) (l [ pF ]I) (k [ pF ]I)} {ends (σ ∘ (δ ,I l) ∘ pF) (k [ pF ]I) on-face} {agree} {refl} f

    opaque
      unfolding side

      side[] : ∀ {Θ Ω} (δ : Sub Θ Δ) (l k : Int Θ) (g : r [ δ ]I ∪ (opposite k ∪ k) ≡ finish) (τ : Sub Ω Θ) →
        side δ l k g [ τ ] refl ≡ side (δ ∘ τ) (l [ τ ]I) (k [ τ ]I) (cong (_[ τ ]I) g)
      side[] δ l k g τ = split-equal {A = A [ (σ ∘ (δ ,I l) ∘ τ) ,I (k [ τ ]I) ]T} {r [ δ ∘ τ ]I} {opposite (k [ τ ]I) ∪ k [ τ ]I}
        {b = agree (δ ∘ τ) (l [ τ ]I) (k [ τ ]I)} (fill[] (δ ∘ pF) (l [ pF ]I) (k [ pF ]I) (τ ↑F)) refl

    face : Int (Δ ▷I)
    face = r [ pI ]I ∪ (opposite qI ∪ qI)

    -- The first new place is the one on the path, and the second is the one on the line.
    line : Sub (Δ ▷I ▷I) (Γ ▷I)
    line = (σ ∘ (pI ↑I)) ,I (qI [ pI ]I)

    sides : Tm (Δ ▷I ▷I ▷F face [ pI ]I) (A [ line ∘ pF ]T)
    sides = side (pI ∘ pI ∘ pF) (qI [ pF ]I) (qI [ pI ∘ pF ]I) on-face

    base : Tm (Δ ▷I) (A [ line ∘ ⟨ start ⟩I ]T)
    base = at (σ ∘ ⟨ start ⟩I ∘ pI) (t [ pI ] refl) qI

    base-is-side : ∀ {Θ} (δ : Sub Θ Δ) (k : Int Θ) (g : r [ δ ]I ∪ (opposite k ∪ k) ≡ finish) → at (σ ∘ (δ ,I start)) (t [ δ ] refl) k ≡ side δ start k g
    base-is-side δ k g = on-both {A = A [ (σ ∘ (δ ,I start)) ,I k ]T} {r [ δ ]I} {opposite k ∪ k} g _ _
      (sym (trans (side[] δ start k g pF) (trans (on-fill (δ ∘ pF) start (k [ pF ]I) (cong (_[ pF ]I) g) on-face) (fill-start (δ ∘ pF) (k [ pF ]I)))))
      (trans (same-ends (σ ∘ (δ ,I start) ∘ pF) (t [ δ ∘ pF ] refl) (k [ pF ]I) on-face)
        (sym (trans (side[] δ start k g pF) (on-ends (δ ∘ pF) start (k [ pF ]I) (cong (_[ pF ]I) g) on-face))))

    begins : Sub (Δ ▷I ▷F face) (Δ ▷I ▷I ▷F face [ pI ]I)
    begins = sides-start {r = face} refl

    meet : base [ pF {r = face} ] refl ≡ sides [ begins ] refl
    meet = trans (base-is-side (pI ∘ pF) (qI [ pF ]I) on-face) (sym (side[] (pI ∘ pI ∘ pF) (qI [ pF ]I) (qI [ pI ∘ pF ]I) on-face begins))

    carried-line : Tm (Δ ▷I) (A [ (σ ∘ ⟨ finish ⟩I) ↑I ]T)
    carried-line = Along.composed C T line {face} {face [ pI ]I} refl sides base meet

    -- Where the face is reached, the result is the side at the finish.
    line-is-side : ∀ {Θ} (τ : Sub Θ (Δ ▷I)) (g : face [ τ ]I ≡ finish) → carried-line [ τ ] refl ≡ side (pI ∘ τ) finish (qI [ τ ]I) g
    line-is-side τ g = trans (Along.composed-reached C T line {face} {face [ pI ]I} refl sides base meet τ g g)
      (side[] (pI ∘ pI ∘ pF) (qI [ pF ]I) (qI [ pI ∘ pF ]I) on-face ((τ ,I finish) ,F g))

    at-end : (k : Int Δ) (f : opposite k ∪ k ≡ finish) → carried-line [ ⟨ k ⟩I ] refl ≡ ends (σ ∘ ⟨ finish ⟩I) k f
    at-end k f = trans (line-is-side ⟨ k ⟩I (cong (r ∪_) f)) (on-ends id finish k (cong (r ∪_) f) f)

    carried : Tm Δ (P [ σ ∘ ⟨ finish ⟩I ]T)
    carried = along {A = A [ (σ ∘ ⟨ finish ⟩I) ↑I ]T} {x [ σ ∘ ⟨ finish ⟩I ] refl} {y [ σ ∘ ⟨ finish ⟩I ] refl} carried-line (at-end start refl) (at-end finish refl)
      (cong (_[ σ ∘ ⟨ finish ⟩I ]T) path)

  module _ {Δ Θ} (σ : Sub (Δ ▷I) Γ) (r : Int Δ) (h : Still σ r) (t : Tm Δ (P [ σ ∘ ⟨ start ⟩I ]T)) (δ : Sub Θ Δ) where
    private
      module H = Along-line σ r h t
      module H' = Along-line (σ ∘ (δ ↑I)) (r [ δ ]I) (still-at h δ qI) (t [ δ ] refl)

    opaque
      unfolding Along-line.side

      side-moved : ∀ {Ω} (ρ : Sub Ω Θ) (l k : Int Ω) (g : r [ δ ∘ ρ ]I ∪ (opposite k ∪ k) ≡ finish) → H.side (δ ∘ ρ) l k g ≡ H'.side ρ l k g
      side-moved ρ l k g = refl

    on-moved : H.face [ pI ∘ (δ ↑I ↑I) ∘ pF {r = H'.face [ pI ]I} ]I ≡ finish
    on-moved = on-face {r = H'.face [ pI ]I}

    sides-moved : H.sides [ ((δ ↑I ↑I) ∘ pF) ,F on-moved ] refl ≡ H'.sides
    sides-moved = trans (H.side[] (pI ∘ pI ∘ pF) (qI [ pF ]I) (qI [ pI ∘ pF ]I) on-face (((δ ↑I ↑I) ∘ pF) ,F on-moved))
      (side-moved (pI ∘ pI ∘ pF) (qI [ pF ]I) (qI [ pI ∘ pF ]I) on-face)

    line-moved : H.carried-line [ δ ↑I ] refl ≡ H'.carried-line
    line-moved = composed-moved C T H.line {H.face} {H.face [ pI ]I} {refl} {H.sides} {H.base} {H.meet} (δ ↑I) {H'.line} {H'.face} {H'.face [ pI ]I} {refl} {H'.sides} {H'.base}
      {H'.meet} refl refl refl on-moved refl sides-moved refl (at[] (σ ∘ ⟨ start ⟩I ∘ pI) (t [ pI ] refl) qI (δ ↑I)) refl

    moved : H.carried [ δ ] refl ≡ H'.carried
    moved = same-along {σ = σ ∘ (δ ,I finish)} line-moved

  -- Where the line is constant and the face is reached, the path stays the same.
  carried-stays : ∀ {Δ} (τ : Sub Δ Γ) (r : Int Δ) (h : Still (τ ∘ pI) r) (t : Tm Δ (P [ τ ]T)) → r ≡ finish → Along-line.carried (τ ∘ pI) r h t ≡ t
  carried-stays τ r h t f = trans (same-along {σ = τ} {d' = refl} {refl}
      (trans (H.line-is-side id everywhere) (trans (H.on-fill pI finish qI everywhere (cong (_[ pI ]I) f)) (H.fill-stays pI finish qI (cong (_[ pI ]I) f) refl refl))))
    (whole (cong (_[ τ ]T) path) t)
    where
    module H = Along-line (τ ∘ pI) r h t
    everywhere : H.face ≡ finish
    everywhere = cong (λ v → v [ pI ]I ∪ (opposite qI ∪ qI)) f

  stays : ∀ {Δ} {σ : Sub (Δ ▷I) Γ} (τ : Sub Δ Γ) → σ ≡ τ ∘ pI → (r : Int Δ) (h : Still σ r) (t : Tm Δ (P [ σ ∘ ⟨ start ⟩I ]T)) → r ≡ finish →
    (e : P [ σ ∘ ⟨ finish ⟩I ]T ≡ P [ σ ∘ ⟨ start ⟩I ]T) → Along-line.carried σ r h t ≡ t [ id ] e
  stays τ refl r h t f e = carried-stays τ r h t f

paths : {A : Ty (Γ ▷I) i} {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)} {P : Ty Γ i} → P ≡ Path A x y → Composition A → Transport A → Transport P
paths {A = A} {x} {y} {P} path C T = record { transport = Along-line.carried ; transport[] = moved ; transport-reached = λ σ r h t f c e → stays (σ ∘ ⟨ start ⟩I) c r h t f e }
  where
  open Carry {A = A} {x} {y} {P} path C T
