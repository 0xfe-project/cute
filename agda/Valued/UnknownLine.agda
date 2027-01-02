import Cubes.Decisions

module Valued.UnknownLine (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Equality
open import Agda.Primitive using (Propω; Setω)
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Regions Variables
open import Valued.LineRegions Variables decisions
open import Valued.Moves Variables
open import Valued.Cubes Variables using (yoᵛ)
open import Valued.Joins Variables using (same-terms; moved-terms)
open import Valued.PartialTerms Variables decisions
open import Valued.PartlyKnown Variables
open import Valued.UnknownTerms Variables
open import Valued.UnknownOperations Variables decisions

-- The type that is known where every place of the line is in the region
along-line : (P : Partlyᵛ (Γᵛ ▷Iᵛ) i) → Kan (Γᵛ ▷Rᵛ alwaysᴿ (where-known P) ▷Iᵛ) i
along-line P = known-there P [ _,Rᵛ_ {K = where-known P} (pRᵛ {K = alwaysᴿ (where-known P)} ↑Iᵛ) (always-inside {K = where-known P}) ]ᴷᵛ

-- A line of partly known types that stays the same where r is reached
record Unchangingᵖ {Γ : Conᵛ} {i : Nat} (P : Partlyᵛ (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) : Propω₁ where
  constructor unchangingᵖ
  field
    types-stay : ∀ {Δ} (σ : Subᵛ Δ Γ) → r [ ⌊ σ ⌋ˢ ]I ≡ finish → Unknownᵛ (P [ σ ,Iᵛ finish ]ᴾᵛ) ≡ω Unknownᵛ (P [ σ ,Iᵛ start ]ᴾᵛ)
    known-stays : Unchangingᵛ (along-line P) r
open Unchangingᵖ public

_[_]ᵖᵘ : {P : Partlyᵛ (Γᵛ ▷Iᵛ) i} {r : Int ⌊ Γᵛ ⌋} → Unchangingᵖ P r → (σ : Subᵛ Δᵛ Γᵛ) → Unchangingᵖ (P [ σ ↑Iᵛ ]ᴾᵛ) (r [ ⌊ σ ⌋ˢ ]I)
_[_]ᵖᵘ {P = P} {r} c σ = unchangingᵖ (λ τ f → types-stay c (σ ∘ᵛ τ) f)
  (congω (_[ (_↑Fᵛ {r = r} (_↑Rᵛ {K = alwaysᴿ (where-known P)} σ)) ↑Iᵛ ]ᴷᵛ) (known-stays c))

module Carry-unknown {Γ : Conᵛ} {i : Nat} (P : Partlyᵛ (Γ ▷Iᵛ) i) (r : Int ⌊ Γ ⌋) (c : Unchangingᵖ P r) (t : Tmᵛ Γ (Unknownᵛ (P [ ⟨ start ⟩Iᵛ ]ᴾᵛ))) where
  before = P [ ⟨ start ⟩Iᵛ ]ᴾᵛ
  after = P [ ⟨ finish ⟩Iᵛ ]ᴾᵛ

  O : Regionᵛ Γ
  O = alwaysᴿ (where-known P)

  type-along : (k : Int ⌊ Γ ⌋) → type-of (along-line P) [ ⟨ k ⟩Iᵛ ]ᵛᵀ ≡ω Unknownᵛ (P [ ⟨ k ⟩Iᵛ ∘ᵛ pRᵛ {K = O} ]ᴾᵛ)
  type-along k = symω (Unknown-reachedᵛ (P [ ⟨ k ⟩Iᵛ ∘ᵛ pRᵛ {K = O} ]ᴾᵛ) (everywhere-at {K = where-known P [ pRᵛ {K = O} ↑Iᵛ ]ᴿ} (always-inside {K = where-known P}) ⟨ k ⟩Iᵛ))

  on-line : Tmᵛ (Γ ▷Rᵛ O) (Unknownᵛ (after [ pRᵛ {K = O} ]ᴾᵛ))
  on-line = transpᵛ (along-line P) r (known-stays c) (t [ pRᵛ {K = O} ]ᵛ type-along start) (symω (type-along finish))

  unmoved : Tmᵛ (Γ ▷Fᵛ r) (Unknownᵛ (after [ pFᵛ {r = r} ]ᴾᵛ))
  unmoved = t [ pFᵛ {r = r} ]ᵛ types-stay c (pFᵛ {r = r}) on-face

  seen : ⌊ unmoved ⌋ᵗ ≡ ⌊ on-line ⌋ᵗ [ pF ] refl
  seen = sym (transp-reached {A = whole P [ pF ↑I ]T} {c = cong (_[ (_↑F {r = r} (pF {r = r})) ↑I ]T) (syn-unchanging {A = along-line P} {r} (known-stays c))} on-face)

  module On-r = On-face (Unknownᵛ after) r ⌊ on-line ⌋ᵗ unmoved seen

  agree : ∀ Ψ (σ : Subᵛ (yoᵛ Ψ) Γ) (a : Everywhere (O [ σ ]ᴿ)) (b : Everywhere (faceᴿ r [ σ ]ᴿ)) → on-line [ _,Rᵛ_ {K = O} σ a ]ᵛ refl ≡ω On-r.on-region [ _,Rᵛ_ {K = faceᴿ r} σ b ]ᵛ refl
  agree Ψ σ a b = transω (transp-reachedᵛ {A = along-line P [ _,Rᵛ_ {K = O} σ a ↑Iᵛ ]ᴷᵛ} (face-reached b)) (symω (On-r.on-region-at σ b))

  module Known = Both (Unknownᵛ after) O (faceᴿ r) on-line On-r.on-region On-r.syn-on-region agree

  opaque
    carried : Tmᵛ Γ (Unknownᵛ after)
    carried = completed (allowed P) after (O ∪ᴿ faceᴿ r) Known.both-terms

    carried-is : carried ≡ω completed (allowed P) after (O ∪ᴿ faceᴿ r) Known.both-terms
    carried-is = refl

    syn-carried : (c' : Unchanging (whole P) r) → ⌊ carried ⌋ᵗ ≡ transp (whole P) r c' ⌊ t ⌋ᵗ refl
    syn-carried c' = trans (syn-completed (allowed P) after (O ∪ᴿ faceᴿ r) Known.both-terms) Known.syn-both

  carried-reached : (f : r ≡ finish) → carried ≡ω t [ idᵛ ]ᵛ types-stay c idᵛ f
  carried-reached f = transω carried-is (transω (completed-reached (allowed P) after (O ∪ᴿ faceᴿ r) Known.both-terms all) (transω (Known.both-second idᵛ all (face-everywhere f)) (On-r.on-region-there f)))
    where
    all : Everywhere (O ∪ᴿ faceᴿ r)
    all = everywhere-second {K = O} {faceᴿ r} (face-everywhere f)

  -- Where the line is inside everywhere, the element is carried along the known line.
  carried-along : (f : Everywhere O) → carried ≡ω on-line [ _,Rᵛ_ {K = O} idᵛ f ]ᵛ refl
  carried-along f = transω carried-is (transω (completed-reached (allowed P) after (O ∪ᴿ faceᴿ r) Known.both-terms all) (Known.both-first idᵛ all f))
    where
    all : Everywhere (O ∪ᴿ faceᴿ r)
    all = everywhere-first {K = O} {faceᴿ r} f

open Carry-unknown using (carried; carried-is; syn-carried; carried-reached; carried-along)

carried-moved : (P : Partlyᵛ (Γᵛ ▷Iᵛ) i) (r : Int ⌊ Γᵛ ⌋) (c : Unchangingᵖ P r) (t : Tmᵛ Γᵛ (Unknownᵛ (P [ ⟨ start ⟩Iᵛ ]ᴾᵛ))) (σ : Subᵛ Δᵛ Γᵛ) →
  carried P r c t [ σ ]ᵛ refl ≡ω carried (P [ σ ↑Iᵛ ]ᴾᵛ) (r [ ⌊ σ ⌋ˢ ]I) (c [ σ ]ᵖᵘ) (t [ σ ]ᵛ refl)
carried-moved P r c t σ = transω (congω (λ x → x [ σ ]ᵛ refl) (carried-is P r c t))
  (transω (completed-moved (allowed P) Here.after (Here.O ∪ᴿ faceᴿ r) Here.Known.both-terms σ)
  (transω (same-completing (allowed P) There.after (There.O ∪ᴿ faceᴿ (r [ ⌊ σ ⌋ˢ ]I)) known-moved) (symω (carried-is (P [ σ ↑Iᵛ ]ᴾᵛ) (r [ ⌊ σ ⌋ˢ ]I) (c [ σ ]ᵖᵘ) (t [ σ ]ᵛ refl)))))
  where
  module Here = Carry-unknown P r c t
  module There = Carry-unknown (P [ σ ↑Iᵛ ]ᴾᵛ) (r [ ⌊ σ ⌋ˢ ]I) (c [ σ ]ᵖᵘ) (t [ σ ]ᵛ refl)
  known-moved : Here.Known.both-terms [ _↑Rᵛ {K = Here.O ∪ᴿ faceᴿ r} σ ]ᵛ refl ≡ω There.Known.both-terms
  known-moved = Both-moved.both-moved (Unknownᵛ Here.after) Here.O (faceᴿ r) Here.on-line Here.On-r.on-region Here.On-r.syn-on-region Here.agree σ
    There.On-r.on-region There.On-r.syn-on-region There.agree
    (On-face-moved.on-region-moved (Unknownᵛ Here.after) r ⌊ Here.on-line ⌋ᵗ Here.unmoved Here.seen σ There.unmoved There.seen refl)
