module Terms.Compositions where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Terms.TypesEqual
open import Terms.Ways

-- Two lines of elements and a base in a line of types
record Fitting {Γ : Con} {i : Nat} (L : Ty (Γ ▷I) i) (r o : Int Γ) (x : Tm (Γ ▷F r ▷I) (L [ pF ↑I ]T)) (y : Tm (Γ ▷F o ▷I) (L [ pF ↑I ]T)) (a : Tm Γ (L [ ⟨ start ⟩I ]T)) : Prop where
  constructor fitting
  field
    x-start : a [ pF {r = r} ] refl ≡ x [ ⟨ start ⟩I ] refl
    y-start : a [ pF {r = o} ] refl ≡ y [ ⟨ start ⟩I ] refl
    meet : ∀ {Δ} (σ : Sub Δ Γ) (f : r [ σ ]I ≡ finish) (g : o [ σ ]I ≡ finish) → x [ (σ ,F f) ↑I ] refl ≡ y [ (σ ,F g) ↑I ] refl

-- Everything is carried to the finish of the line and composed there.
module _ {Γ : Con} {i : Nat} (L : Ty (Γ ▷I) i) (r o : Int Γ) (x : Tm (Γ ▷F r ▷I) (L [ pF ↑I ]T)) (y : Tm (Γ ▷F o ▷I) (L [ pF ↑I ]T)) (a : Tm Γ (L [ ⟨ start ⟩I ]T)) (w : Fitting L r o x y a) where
  x-arrives : Tm (Γ ▷F r ▷I) (L [ ⟨ finish ⟩I ∘ pF ∘ pI ]T)
  x-arrives = arrive (L [ pF ↑I ]T) x

  y-arrives : Tm (Γ ▷F o ▷I) (L [ ⟨ finish ⟩I ∘ pF ∘ pI ]T)
  y-arrives = arrive (L [ pF ↑I ]T) y

  base-arrives : Tm Γ (L [ ⟨ finish ⟩I ]T)
  base-arrives = transp L start (unchanging-nowhere {A = L}) a refl

  arrivals-meet : ∀ {Δ} (σ : Sub Δ Γ) (k : Int Δ) (f : r [ σ ]I ≡ finish) (g : o [ σ ]I ≡ finish) → x-arrives [ (σ ,F f) ,I k ] refl ≡ y-arrives [ (σ ,F g) ,I k ] refl
  arrivals-meet σ k f g = cong (λ (v : Tm (_ ▷I) (L [ σ ↑I ]T)) → arrive (L [ σ ↑I ]T) v [ ⟨ k ⟩I ] refl) {x [ (σ ,F f) ↑I ] refl} {y [ (σ ,F g) ↑I ] refl} (Fitting.meet w σ f g)

  arrival-meeting : Meeting (L [ ⟨ finish ⟩I ]T) r o x-arrives y-arrives base-arrives
  arrival-meeting = meeting (cong (λ v → transp (L [ pF ↑I ]T) start (unchanging-nowhere {A = L [ pF ↑I ]T}) v refl) (Fitting.x-start w))
    (cong (λ v → transp (L [ pF ↑I ]T) start (unchanging-nowhere {A = L [ pF ↑I ]T}) v refl) (Fitting.y-start w)) arrivals-meet

  opaque
    compose-along : Tm Γ (L [ ⟨ finish ⟩I ]T)
    compose-along = compose (L [ ⟨ finish ⟩I ]T) r o x-arrives y-arrives base-arrives arrival-meeting

    compose-along-first : ∀ {Δ} (σ : Sub Δ Γ) (f : r [ σ ]I ≡ finish) → compose-along [ σ ] refl ≡ x [ (σ ,F f) ,I finish ] refl
    compose-along-first σ f = compose-first (L [ ⟨ finish ⟩I ]T) r o x-arrives y-arrives base-arrives arrival-meeting σ f

    compose-along-second : ∀ {Δ} (σ : Sub Δ Γ) (g : o [ σ ]I ≡ finish) → compose-along [ σ ] refl ≡ y [ (σ ,F g) ,I finish ] refl
    compose-along-second σ g = compose-second (L [ ⟨ finish ⟩I ]T) r o x-arrives y-arrives base-arrives arrival-meeting σ g

    -- The same without staying at the base where no side is reached
    plain-along : Tm Γ (L [ ⟨ finish ⟩I ]T)
    plain-along = compose-plain (L [ ⟨ finish ⟩I ]T) r o x-arrives y-arrives base-arrives arrival-meeting

    plain-along-first : ∀ {Δ} (σ : Sub Δ Γ) (f : r [ σ ]I ≡ finish) → plain-along [ σ ] refl ≡ x [ (σ ,F f) ,I finish ] refl
    plain-along-first σ f = compose-plain-first (L [ ⟨ finish ⟩I ]T) r o x-arrives y-arrives base-arrives arrival-meeting σ f

    plain-along-second : ∀ {Δ} (σ : Sub Δ Γ) (g : o [ σ ]I ≡ finish) → plain-along [ σ ] refl ≡ y [ (σ ,F g) ,I finish ] refl
    plain-along-second σ g = compose-plain-second (L [ ⟨ finish ⟩I ]T) r o x-arrives y-arrives base-arrives arrival-meeting σ g
