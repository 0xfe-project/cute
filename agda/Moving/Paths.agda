import Cubes.Decisions

module Moving.Paths (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Equality
open import Syntax.Contexts
open import Syntax.Paths
open import Cubes.KanTypes Variables using (raw)
open import Cubes.Points Variables using (Pathᶜ)
import Cubes.Paths
import Cubes.Contexts
open import Moving.Base Variables
open import Moving.Whole Variables
open import Moving.Said Variables
import Model.Paths
open import Valued.Contexts Variables using (pIᵛ; both)
open import Valued.Moves Variables using (Whole-kan; type-of)
open import Valued.Paths Variables using (Pathᵛ)
open import Valued.Ends Variables decisions using (ends-ofᵛ)
open import Valued.PathType Variables decisions using (Pathᴷ; Pathᴷ-[]; Pathᴷ-type)
open Model.Paths sorts substitutions contexts

private
  module O = Model.Paths.PathOperations (Cubes.Paths.operations Variables)
  module L = Model.Paths.PathLaws (Cubes.Paths.laws Variables)
  module X = Model.Paths.PathExtensionality (Cubes.Paths.extensionality Variables)

-- The ends of a path, after variables are replaced
moved-end : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {A : Ty (Γ ▷I) i} (Aᴷ : Tyᴹ (Γᴹ ▷Iᴹ) i A) {r : Int Γ} (rᴹ : Intᴹ Γᴹ r) {x : Tm Γ (A [ ⟨ r ⟩I ]T)} → Tmᴹ Γᴹ (Aᴷ [ oneI rᴹ ]Tᴹ) x → {σ : Sub Δ Γ} (σᴹ : Subᴹ Δᴹ Γᴹ σ) →
  Tmᴹ Δᴹ (Aᴷ [ upI σᴹ ]Tᴹ [ oneI (rᴹ [ σᴹ ]Iᴹ) ]Tᴹ) (x [ σ ] refl)
moved-end Aᴷ rᴹ xᴹ σᴹ = _[_]ᴹ_ {Aᴹ = Aᴷ [ oneI rᴹ ]Tᴹ} {Bᴹ = Aᴷ [ upI σᴹ ]Tᴹ [ oneI (rᴹ [ σᴹ ]Iᴹ) ]Tᴹ} xᴹ σᴹ refl

opaque
  unfolding type-of pIᵛ Pathᵛ

  whole-Path : {Γᴹ : Conᴹ Γ} {A : Ty (Γ ▷I) i} {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)} (Aᴷ : Tyᴹ (Γᴹ ▷Iᴹ) i A) → Tmᴹ Γᴹ (Aᴷ [ oneI startᴹ ]Tᴹ) x → Tmᴹ Γᴹ (Aᴷ [ oneI finishᴹ ]Tᴹ) y →
    Whole-kan (with-con Γᴹ) i
  whole-Path {Γᴹ = Γᴹ} Aᴷ xᴹ yᴹ = Pathᴷ {Γᵛ = with-con Γᴹ} (ends-ofᵛ (with-kan Aᴷ) (both _ xᴹ) (both _ yᴹ))

  whole-Path-says : {Γᴹ : Conᴹ Γ} {A : Ty (Γ ▷I) i} {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)} (Aᴷ : Tyᴹ (Γᴹ ▷Iᴹ) i A) (xᴹ : Tmᴹ Γᴹ (Aᴷ [ oneI startᴹ ]Tᴹ) x) (yᴹ : Tmᴹ Γᴹ (Aᴷ [ oneI finishᴹ ]Tᴹ) y) →
    plain (whole-Path Aᴷ xᴹ yᴹ) ≡ω both (Path A x y) (Pathᶜ (raw Aᴷ) xᴹ yᴹ)
  whole-Path-says {Γᴹ = Γᴹ} Aᴷ xᴹ yᴹ = Pathᴷ-type {Γᵛ = with-con Γᴹ} {Q = ends-ofᵛ (with-kan Aᴷ) (both _ xᴹ) (both _ yᴹ)}

  whole-Path-[] : {Γᴹ : Conᴹ Γ} {Δᴹ : Conᴹ Δ} {A : Ty (Γ ▷I) i} {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)} (Aᴷ : Tyᴹ (Γᴹ ▷Iᴹ) i A) (xᴹ : Tmᴹ Γᴹ (Aᴷ [ oneI startᴹ ]Tᴹ) x) (yᴹ : Tmᴹ Γᴹ (Aᴷ [ oneI finishᴹ ]Tᴹ) y)
    {σ : Sub Δ Γ} (σᴹ : Subᴹ Δᴹ Γᴹ σ) → whole-Path Aᴷ xᴹ yᴹ [ σᴹ ]ʷ ≡ω whole-Path (Aᴷ [ upI σᴹ ]Tᴹ) (moved-end Aᴷ startᴹ xᴹ σᴹ) (moved-end Aᴷ finishᴹ yᴹ σᴹ)
  whole-Path-[] Aᴷ xᴹ yᴹ σᴹ = Pathᴷ-[] (ends-ofᵛ (with-kan Aᴷ) (both _ xᴹ) (both _ yᴹ)) (with-sub σᴹ)

Path-with : {Γᴹ : Conᴹ Γ} {A : Ty (Γ ▷I) i} {x : Tm Γ (A [ ⟨ start ⟩I ]T)} {y : Tm Γ (A [ ⟨ finish ⟩I ]T)} (Aᴷ : Tyᴹ (Γᴹ ▷Iᴹ) i A) → Tmᴹ Γᴹ (Aᴷ [ oneI startᴹ ]Tᴹ) x → Tmᴹ Γᴹ (Aᴷ [ oneI finishᴹ ]Tᴹ) y → Tyᴹ Γᴹ i (Path A x y)
Path-with Aᴷ xᴹ yᴹ = said-as (Pathᶜ (raw Aᴷ) xᴹ yᴹ) (whole-Path Aᴷ xᴹ yᴹ) (whole-Path-says Aᴷ xᴹ yᴹ)

operations : PathOperations
operations = record
  { Pathᴹ = Path-with
  ; alongᴹ = λ {Cᴹ = Cᴷ} {Aᴹ = Aᴷ} {xᴹ} {yᴹ} tᴹ a b e → O.alongᴹ {Cᴹ = raw Cᴷ} {Aᴹ = raw Aᴷ} {xᴹ} {yᴹ} tᴹ a b (raw-is e)
  ; pointᴹ = λ {Cᴹ = Cᴷ} {Dᴹ = Dᴷ} {Aᴹ = Aᴷ} {xᴹ} {yᴹ} tᴹ e rᴹ d → O.pointᴹ {Cᴹ = raw Cᴷ} {Dᴹ = raw Dᴷ} {Aᴹ = raw Aᴷ} {xᴹ} {yᴹ} tᴹ (raw-is e) rᴹ (raw-is d)
  }

laws : PathLaws operations
laws = record
  { Path[]ᴹ = λ {Aᴹ = Aᴷ} {xᴹ} {yᴹ} {σᴹ} a b → said-moved _ (whole-Path Aᴷ xᴹ yᴹ) (whole-Path-says Aᴷ xᴹ yᴹ) σᴹ _ (whole-Path-says (Aᴷ [ upI σᴹ ]Tᴹ) (moved-end Aᴷ startᴹ xᴹ σᴹ) (moved-end Aᴷ finishᴹ yᴹ σᴹ)) (whole-Path-[] Aᴷ xᴹ yᴹ σᴹ)
  ; along[]ᴹ = λ {Aᴹ = Aᴷ} {xᴹ} {yᴹ} {tᴹ} {Cᴷ} {Xᴷ} {σᴹ} f g a b a' b' e e' e'' →
      L.along[]ᴹ {Aᴹ = raw Aᴷ} {xᴹ} {yᴹ} {tᴹ} {raw Cᴷ} {raw Xᴷ} {σᴹ} (raw-is f) (raw-is g) a b a' b' (raw-is e) (raw-is e') (raw-is e'')
  ; point[]ᴹ = λ {Aᴹ = Aᴷ} {xᴹ} {yᴹ} {Cᴷ} {tᴹ} {rᴹ} {Dᴷ} {Xᴷ} {σᴹ} f g e d e' e'' d' →
      L.point[]ᴹ {Aᴹ = raw Aᴷ} {xᴹ} {yᴹ} {raw Cᴷ} {tᴹ} {rᴹ} {raw Dᴷ} {raw Xᴷ} {σᴹ} (raw-is f) (raw-is g) (raw-is e) (raw-is d) (raw-is e') (raw-is e'') (raw-is d')
  ; Pathβᴹ = λ {Aᴹ = Aᴷ} {xᴹ} {yᴹ} {tᴹ} {Cᴷ} {rᴹ} {Dᴷ} a b e e' d → L.Pathβᴹ {Aᴹ = raw Aᴷ} {xᴹ} {yᴹ} {tᴹ} {raw Cᴷ} {rᴹ} {raw Dᴷ} a b (raw-is e) (raw-is e') (raw-is d)
  ; point-startᴹ = λ {Aᴹ = Aᴷ} {xᴹ} {yᴹ} {Cᴷ} {tᴹ} {Dᴷ} e d d' → L.point-startᴹ {Aᴹ = raw Aᴷ} {xᴹ} {yᴹ} {raw Cᴷ} {tᴹ} {raw Dᴷ} (raw-is e) (raw-is d) (raw-is d')
  ; point-finishᴹ = λ {Aᴹ = Aᴷ} {xᴹ} {yᴹ} {Cᴷ} {tᴹ} {Dᴷ} e d d' → L.point-finishᴹ {Aᴹ = raw Aᴷ} {xᴹ} {yᴹ} {raw Cᴷ} {tᴹ} {raw Dᴷ} (raw-is e) (raw-is d) (raw-is d')
  }

extensionality : PathExtensionality operations
extensionality = record
  { Pathηᴹ = λ {Aᴹ = Aᴷ} {xᴹ} {yᴹ} {tᴹ} f g e d a b → X.Pathηᴹ {Aᴹ = raw Aᴷ} {xᴹ} {yᴹ} {tᴹ} (raw-is f) (raw-is g) (raw-is e) (raw-is d) a b
  }

paths : Paths
paths = record { operations = operations ; laws = laws ; extensionality = extensionality }
