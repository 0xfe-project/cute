open import Cubes.Decisions

module Valued.JoinedSmall (decisions : Decisions) where

open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Small
open import Syntax.Kan
open import Cubes.Base
open import Cubes.Contexts
open Contexts contexts
open import Cubes.KanReached using (tm-same)
open import Cubes.Small
open import Cubes.KanSmall decisions
open import Valued.Contexts
open import Valued.Faces
open import Valued.Moves using (whole-tm)
open import Valued.Joins using (sides-startᵛ; sides-finishᵛ; same-terms; moved-terms)
open import Valued.Small
open import Cubes.KanReached using (valued; kind-at)

only-same : {Γᴹ : Conᴹ Γ} {Ψ : Cube} {γ : Sub (cube Ψ) Γ} {x : Elem Γᴹ Ψ γ} {t u : Tm (cube Ψ) Unit} → t ≡ u → {v : Only Ψ t} {w : Only Ψ u} → valued (kind-at (Unitᶜ {Γᴹ = Γᴹ}) x) t v ≡ valued (kind-at (Unitᶜ {Γᴹ = Γᴹ}) x) u w
only-same {Γᴹ = Γᴹ} {x = x} {t} refl {v} {w} = cong (valued (kind-at (Unitᶜ {Γᴹ = Γᴹ}) x) t) (only-equal v w)

none-same : {Γᴹ : Conᴹ Γ} {Ψ : Cube} {γ : Sub (cube Ψ) Γ} {x : Elem Γᴹ Ψ γ} {t u : Tm (cube Ψ) Empty} → t ≡ u → {v : Never} {w : Never} → valued (kind-at (Emptyᶜ {Γᴹ = Γᴹ}) x) t v ≡ valued (kind-at (Emptyᶜ {Γᴹ = Γᴹ}) x) u w
none-same e {v} = never-equal v

opaque
  unfolding Unitᵛ pFᵛ

  joinᵁ : {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) Unitᵛ) (a : Tmᵛ Γᵛ Unitᵛ) → a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl → Tmᵛ Γᵛ Unitᵛ
  joinᵁ {r = r} {s} c u a b = both (comp {A = Unit} {r} {s} c (Whole-tm.syn u) (Whole-tm.syn a) (same-terms b) refl) (joined-unit {r = r} {s} c {a = Whole-tm.syn a} (same-terms b) (Whole-tm.val u) (Whole-tm.val a))

  joinᵁ-syn : {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) Unitᵛ) (a : Tmᵛ Γᵛ Unitᵛ) (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl)
    (b' : ⌊ a ⌋ᵗ [ pF {r = r} ] refl ≡ ⌊ u ⌋ᵗ [ sides-start c ] refl) → ⌊ joinᵁ {r = r} {s} c u a b ⌋ᵗ ≡ comp {A = Unit} {r} {s} c ⌊ u ⌋ᵗ ⌊ a ⌋ᵗ b' refl
  joinᵁ-syn c u a b b' = refl

  joinᵁ-moved : {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) Unitᵛ) (a : Tmᵛ Γᵛ Unitᵛ) (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) (σ : Subᵛ Δᵛ Γᵛ) →
    joinᵁ {r = r} {s} c u a b [ σ ]ᵛ refl ≡ω joinᵁ {r = r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (a [ σ ]ᵛ refl) (moved-terms (_↑Fᵛ {r = r} σ) b)
  joinᵁ-moved c u a b σ = refl

  joinᵁ-reached : {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) Unitᵛ) (a : Tmᵛ Γᵛ Unitᵛ) (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) (f : r ≡ finish) →
    joinᵁ {r = r} {s} c u a b ≡ω u [ sides-finishᵛ {r = r} {s} c f ]ᵛ refl
  joinᵁ-reached {Γᵛ} {r} {s} c u a b f = whole-tm (tm-same {Aᴹ = Unitᶜ} _ _ (comp-reached {A = Unit} {r} {s} {c} {Whole-tm.syn u} {Whole-tm.syn a} {same-terms b} {e = refl} f)
    λ Ψ γ x → only-same {x = x} (cong (λ (v : Tm (Whole-con.syn Γᵛ) Unit) → v [ γ ] refl) (comp-reached {A = Unit} {r} {s} {c} {Whole-tm.syn u} {Whole-tm.syn a} {same-terms b} {e = refl} f)))

opaque
  unfolding Emptyᵛ pFᵛ

  joinᴱ : {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) Emptyᵛ) (a : Tmᵛ Γᵛ Emptyᵛ) → a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl → Tmᵛ Γᵛ Emptyᵛ
  joinᴱ {r = r} {s} c u a b = both (comp {A = Empty} {r} {s} c (Whole-tm.syn u) (Whole-tm.syn a) (same-terms b) refl) (joined-empty {r = r} {s} c {a = Whole-tm.syn a} (same-terms b) (Whole-tm.val a))

  joinᴱ-syn : {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) Emptyᵛ) (a : Tmᵛ Γᵛ Emptyᵛ) (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl)
    (b' : ⌊ a ⌋ᵗ [ pF {r = r} ] refl ≡ ⌊ u ⌋ᵗ [ sides-start c ] refl) → ⌊ joinᴱ {r = r} {s} c u a b ⌋ᵗ ≡ comp {A = Empty} {r} {s} c ⌊ u ⌋ᵗ ⌊ a ⌋ᵗ b' refl
  joinᴱ-syn c u a b b' = refl

  joinᴱ-moved : {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) Emptyᵛ) (a : Tmᵛ Γᵛ Emptyᵛ) (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) (σ : Subᵛ Δᵛ Γᵛ) →
    joinᴱ {r = r} {s} c u a b [ σ ]ᵛ refl ≡ω joinᴱ {r = r [ ⌊ σ ⌋ˢ ]I} {s [ ⌊ σ ⌋ˢ ↑I ]I} (cong (_[ ⌊ σ ⌋ˢ ↑I ]I) c) (u [ _↑Fᵛ {r = s} (σ ↑Iᵛ) ]ᵛ refl) (a [ σ ]ᵛ refl) (moved-terms (_↑Fᵛ {r = r} σ) b)
  joinᴱ-moved c u a b σ = refl

  joinᴱ-reached : {r : Int ⌊ Γᵛ ⌋} {s : Int (⌊ Γᵛ ⌋ ▷I)} (c : s ≡ r [ pI ]I) (u : Tmᵛ (Γᵛ ▷Iᵛ ▷Fᵛ s) Emptyᵛ) (a : Tmᵛ Γᵛ Emptyᵛ) (b : a [ pFᵛ {r = r} ]ᵛ refl ≡ω u [ sides-startᵛ {r = r} {s} c ]ᵛ refl) (f : r ≡ finish) →
    joinᴱ {r = r} {s} c u a b ≡ω u [ sides-finishᵛ {r = r} {s} c f ]ᵛ refl
  joinᴱ-reached {Γᵛ} {r} {s} c u a b f = whole-tm (tm-same {Aᴹ = Emptyᶜ} _ _ (comp-reached {A = Empty} {r} {s} {c} {Whole-tm.syn u} {Whole-tm.syn a} {same-terms b} {e = refl} f)
    λ Ψ γ x → none-same {x = x} (cong (λ (v : Tm (Whole-con.syn Γᵛ) Empty) → v [ γ ] refl) (comp-reached {A = Empty} {r} {s} {c} {Whole-tm.syn u} {Whole-tm.syn a} {same-terms b} {e = refl} f)))
