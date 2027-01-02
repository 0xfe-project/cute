import Cubes.Decisions

module Valued.Arrived (Variables : Prop) (decisions : Cubes.Decisions.Decisions Variables) where

open import Cubes.Decisions Variables

open import Agda.Primitive using (Propω)
open import Equality
open import Syntax.Contexts
open import Syntax.Places
open import Syntax.Faces
open import Terms.EndFaces
open import Terms.Equivalences
open import Terms.Between
open import Terms.Nearest
open import Terms.Carrying
open import Terms.Arrived using (same-near; module Reached; Known; arrived)
open import Terms.Arrival using (module Home)
open import Valued.Contexts Variables
open import Valued.Faces Variables
open import Valued.Moves Variables
open import Valued.Joins Variables using (same-terms; moved-terms)
open import Valued.Covering Variables decisions
open import Valued.Equivalences Variables decisions
open import Valued.Between Variables decisions
open import Valued.Nearest Variables decisions
open import Valued.Carrying Variables decisions
open import Valued.Arrival Variables decisions
open import Valued.ArrivalLaws Variables decisions
open import Valued.ArrivalMoves Variables decisions

same-nearᵛ : {T B : Kan Γᵛ i} {f : Tmᵛ Γᵛ (Arrowᵛ (type-of T) (type-of B))} {y : Tmᵛ Γᵛ (type-of B)} {x x' : Tmᵛ Γᵛ (type-of T)} {l l' : Tmᵛ (Γᵛ ▷Iᵛ) (type-of B [ pIᵛ ]ᵛᵀ)} → x ≡ω x' → l ≡ω l' →
  (a : l [ ⟨ start ⟩Iᵛ ]ᵛ refl ≡ω callᵛ {T = type-of T} {type-of B} f x) (b : l [ ⟨ finish ⟩Iᵛ ]ᵛ refl ≡ω y) (a' : l' [ ⟨ start ⟩Iᵛ ]ᵛ refl ≡ω callᵛ {T = type-of T} {type-of B} f x') (b' : l' [ ⟨ finish ⟩Iᵛ ]ᵛ refl ≡ω y) →
  nearᵛ {T = T} {B} {f} {y} x (line-to-pathᵛ {A = type-of B} {callᵛ {T = type-of T} {type-of B} f x} {y} l a b refl) refl ≡ω nearᵛ {T = T} {B} {f} {y} x' (line-to-pathᵛ {A = type-of B} {callᵛ {T = type-of T} {type-of B} f x'} {y} l' a' b' refl) refl
same-nearᵛ refl refl a b a' b' = refl

-- An element of a fibre of the function that carries along a line, given on a face and extended to the whole, together with the values
module Reachedᵛ {Γ : Conᵛ} {i : Nat} (L : Kan (Γ ▷Iᵛ) i) (w : Int ⌊ Γ ⌋) (y : Tmᵛ Γ (type-of L [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)) (x : Tmᵛ (Γ ▷Fᵛ w) (type-of L [ ⟨ start ⟩Iᵛ ∘ᵛ pFᵛ {r = w} ]ᵛᵀ))
    (h : callᵛ {T = type-of L [ ⟨ start ⟩Iᵛ ∘ᵛ pFᵛ {r = w} ]ᵛᵀ} {type-of L [ ⟨ finish ⟩Iᵛ ∘ᵛ pFᵛ {r = w} ]ᵛᵀ} (along-mapᵛ L {L [ ⟨ finish ⟩Iᵛ ]ᴷᵛ} refl refl [ pFᵛ {r = w} ]ᵛ refl) x ≡ω y [ pFᵛ {r = w} ]ᵛ refl) where
  private
    LF = L [ pFᵛ {r = w} ↑Iᵛ ]ᴷᵛ
    ST = L [ ⟨ start ⟩Iᵛ ]ᴷᵛ
    FT = L [ ⟨ finish ⟩Iᵛ ]ᴷᵛ
    f = along-mapᵛ L {FT} refl refl

  carried : transpᵛ LF start (unchanging-nowhereᵛ {A = LF}) x refl ≡ω y [ pFᵛ {r = w} ]ᵛ refl
  carried = transω (symω (call-alongᵛ LF {L [ ⟨ finish ⟩Iᵛ ∘ᵛ pFᵛ {r = w} ]ᴷᵛ} refl x)) h

  private module V = Homeᵛ L w y x carried (w [ pI ]I) refl (opposite qI) refl (at-ends qI) refl

  settles-startᵛ : V.settlingᵛ [ ⟨ start ⟩Iᵛ ]ᵛ refl ≡ω callᵛ {T = type-of ST} {type-of FT} f V.homeᵛ
  settles-startᵛ = transω V.settling-startᵛ (symω (call-alongᵛ L {FT} refl V.homeᵛ))

  opaque
    unfolding Reached.reached

    reachedᵛ : Tmᵛ Γ (type-of (Fibreᴷ ST FT f y))
    reachedᵛ = nearᵛ {T = ST} {FT} {f} {y} V.homeᵛ (line-to-pathᵛ {A = type-of FT} {callᵛ {T = type-of ST} {type-of FT} f V.homeᵛ} {y} V.settlingᵛ settles-startᵛ V.settling-finishᵛ refl) refl

    reachedᵛ-is : reachedᵛ ≡ω nearᵛ {T = ST} {FT} {f} {y} V.homeᵛ (line-to-pathᵛ {A = type-of FT} {callᵛ {T = type-of ST} {type-of FT} f V.homeᵛ} {y} V.settlingᵛ settles-startᵛ V.settling-finishᵛ refl) refl
    reachedᵛ-is = refl

    syn-reached : (h' : _) → ⌊ reachedᵛ ⌋ᵗ ≡ Reached.reached ⌊ type-of L ⌋ᵀ w ⌊ y ⌋ᵗ ⌊ x ⌋ᵗ h'
    syn-reached h' = same-near {T = ⌊ type-of ST ⌋ᵀ} {⌊ type-of FT ⌋ᵀ} {⌊ f ⌋ᵗ} {⌊ y ⌋ᵗ} (syn-home L w y x carried) (syn-settling L w y x carried)
      (same-terms settles-startᵛ) (same-terms V.settling-finishᵛ) (Reached.settles-start ⌊ type-of L ⌋ᵀ w ⌊ y ⌋ᵗ ⌊ x ⌋ᵗ h') (Home.settling-finish ⌊ type-of L ⌋ᵀ w ⌊ y ⌋ᵗ ⌊ x ⌋ᵗ (same-terms carried))

  opaque
    unfolding reachedᵛ exactlyᵛ

    reached-onᵛ : ∀ {Δ} (σ : Subᵛ Δ Γ) (a : w [ ⌊ σ ⌋ˢ ]I ≡ finish) → reachedᵛ [ σ ]ᵛ refl ≡ω
      exactlyᵛ {T = ST [ σ ]ᴷᵛ} {FT [ σ ]ᴷᵛ} {f [ σ ]ᵛ refl} {y [ σ ]ᵛ refl} (x [ _,Fᵛ_ {r = w} σ a ]ᵛ refl) (moved-terms (_,Fᵛ_ {r = w} σ a) h) refl
    reached-onᵛ σ a = same-nearᵛ {T = ST [ σ ]ᴷᵛ} {FT [ σ ]ᴷᵛ} {f [ σ ]ᵛ refl} {y [ σ ]ᵛ refl} (V.home-onᵛ σ a) (V.settling-onᵛ (σ ∘ᵛ pIᵛ) (cong (_[ pI ]I) a) qI)
      (moved-terms σ settles-startᵛ) (moved-terms σ V.settling-finishᵛ) (symω (moved-terms (_,Fᵛ_ {r = w} σ a) h)) refl

module _ {Γ Δ : Conᵛ} {i : Nat} (L : Kan (Γ ▷Iᵛ) i) (w : Int ⌊ Γ ⌋) (y : Tmᵛ Γ (type-of L [ ⟨ finish ⟩Iᵛ ]ᵛᵀ)) (x : Tmᵛ (Γ ▷Fᵛ w) (type-of L [ ⟨ start ⟩Iᵛ ∘ᵛ pFᵛ {r = w} ]ᵛᵀ))
    (h : callᵛ {T = type-of L [ ⟨ start ⟩Iᵛ ∘ᵛ pFᵛ {r = w} ]ᵛᵀ} {type-of L [ ⟨ finish ⟩Iᵛ ∘ᵛ pFᵛ {r = w} ]ᵛᵀ} (along-mapᵛ L {L [ ⟨ finish ⟩Iᵛ ]ᴷᵛ} refl refl [ pFᵛ {r = w} ]ᵛ refl) x ≡ω y [ pFᵛ {r = w} ]ᵛ refl) (σ : Subᵛ Δ Γ) where
  private
    module B = Reachedᵛ L w y x h
    module A = Reachedᵛ (L [ σ ↑Iᵛ ]ᴷᵛ) (w [ ⌊ σ ⌋ˢ ]I) (y [ σ ]ᵛ refl) (x [ _↑Fᵛ {r = w} σ ]ᵛ refl) (moved-terms (_↑Fᵛ {r = w} σ) h)
    module VB = Homeᵛ L w y x B.carried (w [ pI ]I) refl (opposite qI) refl (at-ends qI) refl
    module VA = Homeᵛ (L [ σ ↑Iᵛ ]ᴷᵛ) (w [ ⌊ σ ⌋ˢ ]I) (y [ σ ]ᵛ refl) (x [ _↑Fᵛ {r = w} σ ]ᵛ refl) A.carried (w [ ⌊ σ ⌋ˢ ∘ pI ]I) refl (opposite qI) refl (at-ends qI) refl
    ST' = L [ σ ,Iᵛ start ]ᴷᵛ
    FT' = L [ σ ,Iᵛ finish ]ᴷᵛ

  reached-moved : B.reachedᵛ [ σ ]ᵛ refl ≡ω A.reachedᵛ
  reached-moved = transω (moved-terms σ B.reachedᵛ-is) (transω
    (same-nearᵛ {T = ST'} {FT'} {along-mapᵛ (L [ σ ↑Iᵛ ]ᴷᵛ) {FT'} refl refl} {y [ σ ]ᵛ refl} (home-moved L w y x B.carried (w [ pI ]I) refl (opposite qI) refl (at-ends qI) refl σ) (settling-moved L w y x B.carried (w [ pI ]I) refl (opposite qI) refl (at-ends qI) refl σ)
      (moved-terms σ B.settles-startᵛ) (moved-terms σ VB.settling-finishᵛ) A.settles-startᵛ VA.settling-finishᵛ) (symω A.reachedᵛ-is))

-- The same where the last type is only known to be equal to the one that the function goes to
module _ {Γ : Conᵛ} {i : Nat} (L : Kan (Γ ▷Iᵛ) i) where
  private
    ST = L [ ⟨ start ⟩Iᵛ ]ᴷᵛ
    FT = L [ ⟨ finish ⟩Iᵛ ]ᴷᵛ

  Knownᵛ : {B : Kan Γ i} (b : B ≡ω FT) (w : Int ⌊ Γ ⌋) (y : Tmᵛ Γ (type-of B)) (x : Tmᵛ (Γ ▷Fᵛ w) (type-of L [ ⟨ start ⟩Iᵛ ∘ᵛ pFᵛ {r = w} ]ᵛᵀ)) → Prop
  Knownᵛ {B} b w y x = callᵛ {T = type-of L [ ⟨ start ⟩Iᵛ ∘ᵛ pFᵛ {r = w} ]ᵛᵀ} {type-of B [ pFᵛ {r = w} ]ᵛᵀ} (along-mapᵛ L {B} b refl [ pFᵛ {r = w} ]ᵛ refl) x ≡ω y [ pFᵛ {r = w} ]ᵛ refl

  known-thereᵛ : {B : Kan Γ i} (b : B ≡ω FT) {w : Int ⌊ Γ ⌋} (y : Tmᵛ Γ (type-of B)) {x : Tmᵛ (Γ ▷Fᵛ w) (type-of L [ ⟨ start ⟩Iᵛ ∘ᵛ pFᵛ {r = w} ]ᵛᵀ)} → Knownᵛ b w y x → Knownᵛ refl w (y [ idᵛ ]ᵛ congω type-of (symω b)) x
  known-thereᵛ refl y h = h

  same-fibreᵛ : {B : Kan Γ i} (b : B ≡ω FT) (y : Tmᵛ Γ (type-of B)) → type-of (Fibreᴷ ST B (along-mapᵛ L {B} b refl) y) ≡ω type-of (Fibreᴷ ST FT (along-mapᵛ L {FT} refl refl) (y [ idᵛ ]ᵛ congω type-of (symω b)))
  same-fibreᵛ refl y = refl

  arrivedᵛ : {B : Kan Γ i} (b : B ≡ω FT) (w : Int ⌊ Γ ⌋) (y : Tmᵛ Γ (type-of B)) (x : Tmᵛ (Γ ▷Fᵛ w) (type-of L [ ⟨ start ⟩Iᵛ ∘ᵛ pFᵛ {r = w} ]ᵛᵀ)) → Knownᵛ b w y x → Tmᵛ Γ (type-of (Fibreᴷ ST B (along-mapᵛ L {B} b refl) y))
  arrivedᵛ b w y x h = Reachedᵛ.reachedᵛ L w (y [ idᵛ ]ᵛ congω type-of (symω b)) x (known-thereᵛ b y h) [ idᵛ ]ᵛ same-fibreᵛ b y

  arrived-onᵛ : {B : Kan Γ i} (b : B ≡ω FT) (w : Int ⌊ Γ ⌋) (y : Tmᵛ Γ (type-of B)) (x : Tmᵛ (Γ ▷Fᵛ w) (type-of L [ ⟨ start ⟩Iᵛ ∘ᵛ pFᵛ {r = w} ]ᵛᵀ)) (h : Knownᵛ b w y x) → ∀ {Δ} (σ : Subᵛ Δ Γ) (a : w [ ⌊ σ ⌋ˢ ]I ≡ finish) →
    arrivedᵛ b w y x h [ σ ]ᵛ refl ≡ω exactlyᵛ {T = ST [ σ ]ᴷᵛ} {B [ σ ]ᴷᵛ} {along-mapᵛ L {B} b refl [ σ ]ᵛ refl} {y [ σ ]ᵛ refl} (x [ _,Fᵛ_ {r = w} σ a ]ᵛ refl) (moved-terms (_,Fᵛ_ {r = w} σ a) h) refl
  arrived-onᵛ refl w y x h σ a = Reachedᵛ.reached-onᵛ L w y x h σ a

  syn-arrived : {B : Kan Γ i} (b : B ≡ω FT) (w : Int ⌊ Γ ⌋) (y : Tmᵛ Γ (type-of B)) (x : Tmᵛ (Γ ▷Fᵛ w) (type-of L [ ⟨ start ⟩Iᵛ ∘ᵛ pFᵛ {r = w} ]ᵛᵀ)) (h : Knownᵛ b w y x) (h' : Known ⌊ type-of L ⌋ᵀ (plain-kind b) w ⌊ y ⌋ᵗ ⌊ x ⌋ᵗ) →
    ⌊ arrivedᵛ b w y x h ⌋ᵗ ≡ arrived ⌊ type-of L ⌋ᵀ (plain-kind b) w ⌊ y ⌋ᵗ ⌊ x ⌋ᵗ h'
  syn-arrived refl w y x h h' = Reachedᵛ.syn-reached L w y x h h'

arrived-moved : {Γ Δ : Conᵛ} {i : Nat} (L : Kan (Γ ▷Iᵛ) i) {B : Kan Γ i} (b : B ≡ω L [ ⟨ finish ⟩Iᵛ ]ᴷᵛ) (w : Int ⌊ Γ ⌋) (y : Tmᵛ Γ (type-of B)) (x : Tmᵛ (Γ ▷Fᵛ w) (type-of L [ ⟨ start ⟩Iᵛ ∘ᵛ pFᵛ {r = w} ]ᵛᵀ)) (h : Knownᵛ L b w y x) (σ : Subᵛ Δ Γ) →
  arrivedᵛ L b w y x h [ σ ]ᵛ refl ≡ω arrivedᵛ (L [ σ ↑Iᵛ ]ᴷᵛ) (congω (_[ σ ]ᴷᵛ) b) (w [ ⌊ σ ⌋ˢ ]I) (y [ σ ]ᵛ refl) (x [ _↑Fᵛ {r = w} σ ]ᵛ refl) (moved-terms (_↑Fᵛ {r = w} σ) h)
arrived-moved L refl w y x h σ = reached-moved L w y x h σ
