module Kernel.Value where

open import Equality using (_≡_; refl; cong)
open import Kernel.Heff
open import Kernel.Interval
open import Kernel.Level
open import Kernel.Syntax

-- Translated from src/cute/kernel/value.hf by Kernel/translate.py. Do not edit it here.

record Eliminator : Set
data Value : Set
data Neutral : Set
data Unfolding : Set
record Environment : Set
data Clo : Set
data Line : Set
data Multi : Set

record Eliminator where
  inductive
  field
    family : String
    levels : List Level
    parameters : List Value
    motiveNames : List String
    motive : Multi
    branches : List (String × (List String) × Multi)
    hypotheses : List (Int × Shape × Value × Value)

data Value where
  VUniv : Level → Value
  VPi : Binder → Value → Clo → Value
  VLam : Binder → Clo → Value
  VSigma : Binder → Value → Clo → Value
  VTuple : Value → Value → Value
  VPathP : String → Line → Value → Value → Value
  VPLam : String → Line → Value
  VDim : Interval → Value
  VGlue : Level → Value → (List (Face × Value)) → Value
  VGlueElement : Value → (List (Face × Value)) → Value → Value
  VData : String → (List Level) → (List Value) → Value
  VCon : String → (List Level) → String → (List Value) → (List Value) → (List Interval) → Value
  VNumeral : String → Int → Value
  VHComp : Value → (List (Face × Line)) → Value → Value
  VNeutral : Neutral → Unfolding → Value
  VLazy : (Run Value) → Value

data Neutral where
  NVar : Int → Neutral
  NConst : String → (List Level) → Neutral
  NMeta : Int → Neutral
  NApp : Neutral → Icit → Value → Neutral
  NFst : Neutral → Neutral
  NSnd : Neutral → Neutral
  NPApp : Neutral → Value → Value → Interval → Neutral
  NTransp : String → Line → Interval → Value → Neutral
  NHComp : Value → (List (Face × Line)) → Value → Neutral
  NUnglue : Value → Neutral → Neutral
  NElim : Eliminator → Neutral → Neutral

data Unfolding where
  Rigid : Unfolding
  Unfolds : String → (Run Value) → Unfolding
  Calculates : String → Primitive → (Run Value) → (List Value) → Unfolding

record Environment where
  inductive
  field
    values : List Value
    levels : List Level

data Clo where
  afterward : Substitution → Clo → Clo
  closure : Environment → Term → Clo
  transportFunction : Icit → Int → Value → Clo → Interval → Value → Clo
  compose-clo : Value → (List ((List Int) × Line)) → Binder → Clo → Clo
  carrier-clo : Line → Interval → Clo
  inductionHypothesis-clo : Eliminator → Value → Shape → Binder → Clo → Clo
  convertRigid-clo : Binder → Value → Clo
  convertRigid-clo2 : Value → Binder → Clo
  partialType-clo : Value → Clo
  hypothesisType-clo : Eliminator → Value → Shape → Binder → Clo → Clo

data Line where
  afterward : Substitution → Line → Line
  line : Environment → Term → Line
  abstracted : Int → Value → Line
  transportGlue-line : Value → Line
  infer-line : Term → Environment → Line

data Multi where
  afterward : Substitution → Multi → Multi
  multi : Environment → Term → Multi

data Global : Set where
  Defined : (Maybe Primitive) → Int → Term → Term → (Run Value) → Global
  Assumed : Int → Term → Global
  Family : Inductive → Global

record Context : Set where
  field
    level : Int
    points : List Int
    faces : Face
    globals : OrdMap String Global
    metas : OrdMap Int Value
    visible : String → Bool
    volatile : Bool
    attempts : Int
    universes : Int
    solved : Int → Maybe Level

Branch : Set
Branch = String × (List String) × Multi

System : Set → Set
System a = List (Face × a)

data Activity (a : Set) : Set where
  Total : a → Activity a
  Partial : (System a) → Activity a

empty : Environment
empty = record { values = [] ; levels = [] }

extend : Context → Context
extend ctx = record ctx { level = (Context.level ctx + 1) }

extendDim : Context → Context
extendDim ctx = record ctx { level = (Context.level ctx + 1) ; points = ((Context.level ctx) ∷ (Context.points ctx)) }

fresh : Context → Value
fresh ctx = VNeutral (NVar (Context.level ctx)) Rigid

freshDim : Context → Interval
freshDim ctx = dimension (Context.level ctx)

under : Context → Face → Context
under ctx f = record ctx { faces = mergeFaces f (Context.faces ctx) }

emptyContext : Context
emptyContext = record { level = 0 ; points = [] ; faces = [] ; globals = map-empty ; metas = map-empty ; visible = (λ _ → True) ; volatile = False ; attempts = 4 ; universes = 0 ; solved = (λ _ → Nothing) }

settledLevel : Context → Level → Run Level
settledLevel ctx l = if list-all (λ v → (v >= 0)) (variablesIn l) then (done l) else stuck

sameLevel : Context → Level → Level → Run Bool
sameLevel ctx l k = if (l == k) then done True else (do
    v1 ← settledLevel ctx l
    v2 ← settledLevel ctx k
    done (v1 == v2))

sameLevels : Context → (List Level) → (List Level) → Run Bool
sameLevels ctx ls ks = if ((list-length ls) == (list-length ks)) then (list-all! (λ (l , k) → sameLevel ctx l k) (list-zip ls ks)) else done False

active-kept : {a : Set} → a → Face → (Activity a) → Activity a
active-kept x g (Total y) = Total y
active-kept x g (Partial ys) = Partial ((g , x) ∷ ys)

active : {a : Set} → Context → (System a) → Activity a
active ctx [] = Partial []
active ctx ((f , x) ∷ rest) = (case restrictFace (Context.faces ctx) f of λ where
    Nothing → active ctx rest
    (Just []) → Total x
    (Just g) → active-kept x g (active ctx rest))

onFaces : {a : Set} → Interval → a → System a
onFaces r x = list-map (λ f → (f , x)) (facesOf r)

inhabited : {a : Set} → (List ((List Int) × a)) → List ((List Int) × a)
inhabited = list-keepIf (λ (f , _) → consistent f)

mapSystem : {a b : Set} → (a → b) → (List ((List Int) × a)) → List ((List Int) × b)
mapSystem g = list-map (λ (f , x) → (f , g x))
