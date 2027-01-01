module Terms.Arrival where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Terms.Faces
open import Terms.EndFaces
open import Syntax.Kan
open import Terms.TypesEqual
open import Terms.Ways
open import Terms.Compositions

opaque
  unfolding turned

  turned-twice : (k : Int Γ) → turned (turned k) ≡ k
  turned-twice k = refl

-- An element at the finish of a line of types that is known, on a face, to be what x is carried to.
-- It is carried home to the start, and from there it can be carried to the finish again, up to a path.
module Home {Γ : Con} {i : Nat} (L : Ty (Γ ▷I) i) (w : Int Γ) (y : Tm Γ (L [ ⟨ finish ⟩I ]T)) (x : Tm (Γ ▷F w) (L [ ⟨ start ⟩I ∘ pF ]T))
    (h : transp (L [ pF ↑I ]T) start (unchanging-nowhere {A = L [ pF ↑I ]T}) x refl ≡ y [ pF ] refl) where

  -- The line from the finish back to the place opposite of the last one
  H : Ty (Γ ▷I ▷I) i
  H = L [ (pI ∘ pI) ,I turned (qI [ pI ]I ∩ qI) ]T

  opaque
    onward : Tm (Γ ▷F w ▷I) (L [ pF ↑I ]T)
    onward = forth (L [ pF ↑I ]T) start (unchanging-nowhere {A = L [ pF ↑I ]T}) x

    onward-is : onward ≡ forth (L [ pF ↑I ]T) start (unchanging-nowhere {A = L [ pF ↑I ]T}) x
    onward-is = refl

    onward-start : onward [ ⟨ start ⟩I ] refl ≡ x
    onward-start = refl

    onward-finish : onward [ ⟨ finish ⟩I ] refl ≡ y [ pF ] refl
    onward-finish = h

  -- What the element was carried from, on the face, and the element itself where the way has not begun
  home-side : Tm (Γ ▷I ▷F w [ pI ]I ▷I) (H [ pF ↑I ]T)
  home-side = onward [ ((pI ∘ pF ∘ pI) ,F cong (_[ pI ]I) on-face) ,I turned (qI [ pF ∘ pI ]I ∩ qI) ] refl

  at-the-start : start {Γ ▷I ▷F opposite qI} ≡ qI [ pF ]I
  at-the-start = cong opposite (sym (on-face {r = opposite qI}))

  home-rest : Tm (Γ ▷I ▷F opposite qI ▷I) (H [ pF ↑I ]T)
  home-rest = y [ pI ∘ pF ∘ pI ] cong (λ k → L [ (pI ∘ pF ∘ pI) ,I turned (k [ pI ]I ∩ qI) ]T) (sym at-the-start)

  not-begun : ∀ {Δ} (σ : Sub Δ Γ) (f : w [ σ ]I ≡ finish) (k : Int Δ) (e : start ≡ k) →
    onward [ ((σ ∘ pI) ,F cong (_[ pI ]I) f) ,I turned (k [ pI ]I ∩ qI) ] refl ≡ y [ σ ∘ pI ] cong (λ k → L [ (σ ∘ pI) ,I turned (k [ pI ]I ∩ qI) ]T) (sym e)
  not-begun σ f k refl = cong (_[ (σ ∘ pI) ,F cong (_[ pI ]I) f ] refl) onward-finish

  home-fitting : Fitting H (w [ pI ]I) (opposite qI) home-side home-rest (y [ pI ] refl)
  home-fitting = fitting (sym (cong (_[ (pI ∘ pF) ,F on-face ] refl) onward-finish)) refl (λ σ f g → not-begun (pI ∘ σ) f (qI [ σ ]I) (cong opposite (sym g)))

  opaque
    -- The element on its way home
    homeward : Tm (Γ ▷I) (L [ pI ,I turned qI ]T)
    homeward = compose-along H (w [ pI ]I) (opposite qI) home-side home-rest (y [ pI ] refl) home-fitting

    homeward-start : homeward [ ⟨ start ⟩I ] refl ≡ y
    homeward-start = compose-along-second H (w [ pI ]I) (opposite qI) home-side home-rest (y [ pI ] refl) home-fitting ⟨ start ⟩I refl

    homeward-on : ∀ {Δ} (σ : Sub Δ Γ) (f : w [ σ ]I ≡ finish) (k : Int Δ) → homeward [ σ ,I k ] refl ≡ onward [ (σ ,F f) ,I turned k ] refl
    homeward-on σ f k = compose-along-first H (w [ pI ]I) (opposite qI) home-side home-rest (y [ pI ] refl) home-fitting (σ ,I k) f

  home : Tm Γ (L [ ⟨ start ⟩I ]T)
  home = homeward [ ⟨ finish ⟩I ] refl

  home-on : ∀ {Δ} (σ : Sub Δ Γ) (f : w [ σ ]I ≡ finish) → home [ σ ] refl ≡ x [ σ ,F f ] refl
  home-on σ f = trans (homeward-on σ f finish) (cong (_[ _,F_ {r = w} σ f ] refl) onward-start)

  opaque
    -- What it is carried to from there
    leaving : Tm (Γ ▷I) L
    leaving = forth L start (unchanging-nowhere {A = L}) home

    leaving-is : leaving ≡ forth L start (unchanging-nowhere {A = L}) home
    leaving-is = refl

    leaving-start : leaving [ ⟨ start ⟩I ] refl ≡ home
    leaving-start = refl

    leaving-finish : leaving [ ⟨ finish ⟩I ] refl ≡ transp L start (unchanging-nowhere {A = L}) home refl
    leaving-finish = refl

  leaving-on : ∀ {Δ} (σ : Sub Δ Γ) (f : w [ σ ]I ≡ finish) (k : Int Δ) → leaving [ σ ,I k ] refl ≡ onward [ (σ ,F f) ,I k ] refl
  leaving-on σ f k = trans (cong (_[ σ ,I k ] refl) leaving-is)
    (trans (cong (λ v → forth (L [ σ ↑I ]T) start (unchanging-nowhere {A = L [ σ ↑I ]T}) v [ ⟨ k ⟩I ] refl) (home-on σ f)) (sym (cong (_[ (σ ,F f) ,I k ] refl) onward-is)))

  -- The way home, seen from the end
  returning : Tm (Γ ▷I) L
  returning = homeward [ pI ,I turned qI ] cong (λ k → L [ pI ,I k ]T) (sym (turned-twice qI))

  returning-start : returning [ ⟨ start ⟩I ] refl ≡ home
  returning-start = refl

  returning-finish : returning [ ⟨ finish ⟩I ] refl ≡ y
  returning-finish = homeward-start

  returning-on : ∀ {Δ} (σ : Sub Δ Γ) (f : w [ σ ]I ≡ finish) (k : Int Δ) → returning [ σ ,I k ] refl ≡ onward [ (σ ,F f) ,I k ] refl
  returning-on σ f k = trans (cong (_[ id ] cong (λ k → L [ σ ,I k ]T) (sym (turned-twice k))) (homeward-on σ f (turned k))) (at-same (sym (turned-twice k)))
    where
    at-same : ∀ {k k'} (e : k ≡ k') → onward [ (σ ,F f) ,I k' ] cong (λ k → L [ σ ,I k ]T) e ≡ onward [ (σ ,F f) ,I k ] refl
    at-same refl = refl

  -- At the start of the path it goes away again, and at the finish it goes back the way it came.
  module _ {Δ : Con} (σ : Sub Δ Γ) (j k : Int Δ) where
    apart : opposite j [ pF {r = opposite j} ∘ pF {r = j [ pF ]I} ]I ≡ finish → j [ pF {r = opposite j} ∘ pF {r = j [ pF ]I} ]I ≡ finish → start ≡ finish
    apart e f = trans (cong opposite (sym f)) e

    opaque
      end-side : at-ends j ≡ finish → Tm Δ (L [ σ ,I k ]T)
      end-side h = split {A = L [ σ ,I k ]T} {opposite j} {j} (ends-cover h) (leaving [ (σ ∘ pF) ,I (k [ pF ]I) ] refl) (returning [ (σ ∘ pF) ,I (k [ pF ]I) ] refl)
        (all-equal (apart (cong (_[ pF ]I) on-face) on-face) _ _) refl

      end-side-start : (h : at-ends j ≡ finish) (f : opposite j ≡ finish) → end-side h ≡ leaving [ σ ,I k ] refl
      end-side-start h f = split-first {A = L [ σ ,I k ]T} {r = opposite j} {j} {ends-cover h} {leaving [ (σ ∘ pF) ,I (k [ pF ]I) ] refl} {returning [ (σ ∘ pF) ,I (k [ pF ]I) ] refl} {all-equal (apart (cong (_[ pF ]I) on-face) on-face) _ _} {refl} f

      end-side-finish : (h : at-ends j ≡ finish) (f : j ≡ finish) → end-side h ≡ returning [ σ ,I k ] refl
      end-side-finish h f = split-second {A = L [ σ ,I k ]T} {r = opposite j} {j} {ends-cover h} {leaving [ (σ ∘ pF) ,I (k [ pF ]I) ] refl} {returning [ (σ ∘ pF) ,I (k [ pF ]I) ] refl} {all-equal (apart (cong (_[ pF ]I) on-face) on-face) _ _} {refl} f

  opaque
    unfolding end-side

    end-side[] : ∀ {Δ Θ} (σ : Sub Δ Γ) (j k : Int Δ) (h : at-ends j ≡ finish) (τ : Sub Θ Δ) → end-side σ j k h [ τ ] refl ≡ end-side (σ ∘ τ) (j [ τ ]I) (k [ τ ]I) (cong (_[ τ ]I) h)
    end-side[] σ j k h τ = refl

  end-side-begins : ∀ {Δ} (σ : Sub Δ Γ) (j : Int Δ) (h : at-ends j ≡ finish) → end-side σ j start h ≡ home [ σ ] refl
  end-side-begins σ j h = on-both {A = L [ σ ,I start ]T} {opposite j} {j} (ends-cover h) _ _
    (trans (end-side[] σ j start h pF) (trans (end-side-start (σ ∘ pF) (j [ pF ]I) start (cong (_[ pF ]I) h) on-face) (cong (_[ σ ∘ pF ] refl) leaving-start)))
    (trans (end-side[] σ j start h pF) (trans (end-side-finish (σ ∘ pF) (j [ pF ]I) start (cong (_[ pF ]I) h) on-face) (cong (_[ σ ∘ pF ] refl) returning-start)))

  end-side-on : ∀ {Δ} (σ : Sub Δ Γ) (f : w [ σ ]I ≡ finish) (j k : Int Δ) (h : at-ends j ≡ finish) → end-side σ j k h ≡ onward [ (σ ,F f) ,I k ] refl
  end-side-on σ f j k h = on-both {A = L [ σ ,I k ]T} {opposite j} {j} (ends-cover h) _ _
    (trans (end-side[] σ j k h pF) (trans (end-side-start (σ ∘ pF) (j [ pF ]I) (k [ pF ]I) (cong (_[ pF ]I) h) on-face) (leaving-on (σ ∘ pF) (cong (_[ pF ]I) f) (k [ pF ]I))))
    (trans (end-side[] σ j k h pF) (trans (end-side-finish (σ ∘ pF) (j [ pF ]I) (k [ pF ]I) (cong (_[ pF ]I) h) on-face) (returning-on (σ ∘ pF) (cong (_[ pF ]I) f) (k [ pF ]I))))

  -- The line of types, at every place of the path
  J : Ty (Γ ▷I ▷I) i
  J = L [ (pI ∘ pI) ,I qI ]T

  settling-side : Tm (Γ ▷I ▷F w [ pI ]I ▷I) (J [ pF ↑I ]T)
  settling-side = onward [ ((pI ∘ pF ∘ pI) ,F cong (_[ pI ]I) on-face) ,I qI ] refl

  settling-ends : Tm (Γ ▷I ▷F at-ends qI ▷I) (J [ pF ↑I ]T)
  settling-ends = end-side (pI ∘ pF ∘ pI) (qI [ pF ∘ pI ]I) qI (cong (_[ pI ]I) on-face)

  ends-at : ∀ {Δ} (σ : Sub Δ (Γ ▷I)) (g : at-ends (qI [ σ ]I) ≡ finish) (k : Int Δ) → settling-ends [ (σ ,F g) ,I k ] refl ≡ end-side (pI ∘ σ) (qI [ σ ]I) k g
  ends-at σ g k = end-side[] (pI ∘ pF ∘ pI) (qI [ pF ∘ pI ]I) qI (cong (_[ pI ]I) on-face) ((σ ,F g) ,I k)

  settling-fitting : Fitting J (w [ pI ]I) (at-ends qI) settling-side settling-ends (home [ pI ] refl)
  settling-fitting = fitting (trans (home-on (pI ∘ pF) on-face) (sym (cong (_[ (pI ∘ pF) ,F on-face ] refl) onward-start)))
    (sym (trans (ends-at pF on-face start) (end-side-begins (pI ∘ pF) (qI [ pF ]I) on-face)))
    (λ σ f g → sym (trans (ends-at (σ ∘ pI) (cong (_[ pI ]I) g) qI) (end-side-on (pI ∘ σ ∘ pI) (cong (_[ pI ]I) f) (qI [ σ ∘ pI ]I) qI (cong (_[ pI ]I) g))))

  opaque
    -- The path from what it is carried to in the end to the element itself
    settling : Tm (Γ ▷I) (L [ ⟨ finish ⟩I ∘ pI ]T)
    settling = plain-along J (w [ pI ]I) (at-ends qI) settling-side settling-ends (home [ pI ] refl) settling-fitting

    settling-start : settling [ ⟨ start ⟩I ] refl ≡ transp L start (unchanging-nowhere {A = L}) home refl
    settling-start = trans (plain-along-second J (w [ pI ]I) (at-ends qI) settling-side settling-ends (home [ pI ] refl) settling-fitting ⟨ start ⟩I at-ends-start)
      (trans (ends-at ⟨ start ⟩I at-ends-start finish) (trans (end-side-start id start finish at-ends-start refl) leaving-finish))

    settling-finish : settling [ ⟨ finish ⟩I ] refl ≡ y
    settling-finish = trans (plain-along-second J (w [ pI ]I) (at-ends qI) settling-side settling-ends (home [ pI ] refl) settling-fitting ⟨ finish ⟩I at-ends-finish)
      (trans (ends-at ⟨ finish ⟩I at-ends-finish finish) (trans (end-side-finish id finish finish at-ends-finish refl) returning-finish))

    settling-on : ∀ {Δ} (σ : Sub Δ Γ) (f : w [ σ ]I ≡ finish) (k : Int Δ) → settling [ σ ,I k ] refl ≡ y [ σ ] refl
    settling-on σ f k = trans (plain-along-first J (w [ pI ]I) (at-ends qI) settling-side settling-ends (home [ pI ] refl) settling-fitting (σ ,I k) f) (cong (_[ σ ,F f ] refl) onward-finish)
