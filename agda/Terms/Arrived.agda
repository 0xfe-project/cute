module Terms.Arrived where

open import Equality
open import Syntax.Contexts hiding (A; B)
open import Syntax.Places
open import Syntax.Faces
open import Syntax.Kan
open import Terms.TypesEqual
open import Terms.Equivalences
open import Terms.Between
open import Terms.Nearest
open import Terms.Arrival
open import Terms.Carrying

same-near : {T B : Ty Γ i} {f : Tm Γ (Arrow T B)} {y : Tm Γ B} {x x' : Tm Γ T} {l l' : Tm (Γ ▷I) (B [ pI ]T)} → x ≡ x' → l ≡ l' →
  (a : l [ ⟨ start ⟩I ] refl ≡ call {T = T} {B} f x) (b : l [ ⟨ finish ⟩I ] refl ≡ y) (a' : l' [ ⟨ start ⟩I ] refl ≡ call {T = T} {B} f x') (b' : l' [ ⟨ finish ⟩I ] refl ≡ y) →
  near {T = T} {B} {f} {y} x (line-to-path {A = B} {call {T = T} {B} f x} {y} l a b refl) refl ≡ near {T = T} {B} {f} {y} x' (line-to-path {A = B} {call {T = T} {B} f x'} {y} l' a' b' refl) refl
same-near refl refl a b a' b' = refl

-- An element of a fibre of that function that is given on a face, extended to the whole of it
module Reached {Γ : Con} {i : Nat} (L : Ty (Γ ▷I) i) (w : Int Γ) (y : Tm Γ (L [ ⟨ finish ⟩I ]T)) (x : Tm (Γ ▷F w) (L [ ⟨ start ⟩I ∘ pF ]T))
    (h : call {T = L [ ⟨ start ⟩I ∘ pF ]T} {L [ ⟨ finish ⟩I ∘ pF ]T} (along-map L refl refl [ pF ] refl) x ≡ y [ pF ] refl) where
  private module H = Home L w y x (trans (sym (call-along (L [ pF ↑I ]T) refl x)) h)

  settles-start : H.settling [ ⟨ start ⟩I ] refl ≡ call {T = L [ ⟨ start ⟩I ]T} {L [ ⟨ finish ⟩I ]T} (along-map L refl refl) H.home
  settles-start = trans H.settling-start (sym (call-along L refl H.home))

  opaque
    unfolding exactly

    reached : Tm Γ (Fibre (L [ ⟨ start ⟩I ]T) (L [ ⟨ finish ⟩I ]T) (along-map L refl refl) y)
    reached = near {T = L [ ⟨ start ⟩I ]T} {L [ ⟨ finish ⟩I ]T} {along-map L refl refl} {y} H.home
      (line-to-path {A = L [ ⟨ finish ⟩I ]T} {call {T = L [ ⟨ start ⟩I ]T} {L [ ⟨ finish ⟩I ]T} (along-map L refl refl) H.home} {y} H.settling settles-start H.settling-finish refl) refl

    reached-on : ∀ {Δ} (σ : Sub Δ Γ) (f : w [ σ ]I ≡ finish) → reached [ σ ] refl ≡
      exactly {T = L [ σ ,I start ]T} {L [ σ ,I finish ]T} {along-map L refl refl [ σ ] refl} {y [ σ ] refl} (x [ σ ,F f ] refl) (cong (_[ σ ,F f ] refl) h) refl
    reached-on σ f = same-near {T = L [ σ ,I start ]T} {L [ σ ,I finish ]T} {along-map L refl refl [ σ ] refl} {y [ σ ] refl} (H.home-on σ f) (H.settling-on (σ ∘ pI) (cong (_[ pI ]I) f) qI)
      (cong (_[ σ ] refl) settles-start) (cong (_[ σ ] refl) H.settling-finish) (sym (cong (_[ σ ,F f ] refl) h)) refl

-- The same where the last type is only known to be equal to the one that the function goes to
module _ {Γ : Con} {i : Nat} (L : Ty (Γ ▷I) i) where
  Known : {B : Ty Γ i} (b : B ≡ L [ ⟨ finish ⟩I ]T) (w : Int Γ) (y : Tm Γ B) (x : Tm (Γ ▷F w) (L [ ⟨ start ⟩I ∘ pF ]T)) → Prop
  Known {B} b w y x = call {T = L [ ⟨ start ⟩I ∘ pF ]T} {B [ pF ]T} (along-map L b refl [ pF ] refl) x ≡ y [ pF ] refl

  arrived : {B : Ty Γ i} (b : B ≡ L [ ⟨ finish ⟩I ]T) (w : Int Γ) (y : Tm Γ B) (x : Tm (Γ ▷F w) (L [ ⟨ start ⟩I ∘ pF ]T)) → Known b w y x → Tm Γ (Fibre (L [ ⟨ start ⟩I ]T) B (along-map L b refl) y)
  arrived b w y x h = Reached.reached L w (y [ id ] sym b) x (known-there b y h) [ id ] same-fibre b y
    where
    known-there : ∀ {B} (b : B ≡ L [ ⟨ finish ⟩I ]T) (y : Tm Γ B) → Known b w y x → Known refl w (y [ id ] sym b) x
    known-there refl y h = h

    same-fibre : ∀ {B} (b : B ≡ L [ ⟨ finish ⟩I ]T) (y : Tm Γ B) → Fibre (L [ ⟨ start ⟩I ]T) B (along-map L b refl) y ≡ Fibre (L [ ⟨ start ⟩I ]T) (L [ ⟨ finish ⟩I ]T) (along-map L refl refl) (y [ id ] sym b)
    same-fibre refl y = refl

  arrived-on : {B : Ty Γ i} (b : B ≡ L [ ⟨ finish ⟩I ]T) (w : Int Γ) (y : Tm Γ B) (x : Tm (Γ ▷F w) (L [ ⟨ start ⟩I ∘ pF ]T)) (h : Known b w y x) → ∀ {Δ} (σ : Sub Δ Γ) (f : w [ σ ]I ≡ finish) →
    arrived b w y x h [ σ ] refl ≡ exactly {T = L [ σ ,I start ]T} {B [ σ ]T} {along-map L b refl [ σ ] refl} {y [ σ ] refl} (x [ σ ,F f ] refl) (cong (_[ σ ,F f ] refl) h) refl
  arrived-on refl w y x h σ f = Reached.reached-on L w y x h σ f
