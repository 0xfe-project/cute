module Kernel.Eval where

open import Equality using (_≡_; refl; cong)
open import Kernel.Heff
open import Kernel.Equivalence
open import Kernel.Interval
open import Kernel.Level
open import Kernel.Syntax
open import Kernel.Value

-- Translated from src/cute/kernel/eval.hf by Kernel/translate.py. Do not edit it here.

data Calculated : Set where
  Natural : Int → Calculated
  Truth : Bool → Calculated

data Found : Set where
  MkFound : Shape → Value → Value → Found

familyNamed : Context → String → Run Inductive
familyNamed ctx x = case map-lookup x (Context.globals ctx) of λ where
    (Just (Family d)) → done d
    _ → stuck

constructorNamed : Context → String → String → Run Constructor
constructorNamed ctx d c = do
    v1 ← familyNamed ctx d
    case constructorOf c v1 of λ where
      (Just k) → done k
      Nothing → stuck

nth : {a : Set} → Int → (List a) → Run a
nth _ [] = stuck
nth i (x ∷ xs) = if (i == 0) then (done x) else (nth (i - 1) xs)

newestFirst : (List Value) → (List Value) → List Value
newestFirst vs env = list-foldl (λ acc v → (v ∷ acc)) env vs

environmentOf : (List Level) → (List Value) → Environment
environmentOf s ps = record { values = list-reverse ps ; levels = s }

levelIn : Environment → Level → Level
levelIn env l = (if list-null (Environment.levels env) then l else instantiated (λ v → fromMaybe (level-variable v) (list-index v (Environment.levels env))) l)

levelsIn : Environment → (List Level) → List Level
levelsIn env ls = list-map (levelIn env) ls

bind : Environment → Value → Environment
bind env v = record env { values = (v ∷ (Environment.values env)) }

argumentsFor : Context → Eliminator → String → Run (List Argument)
argumentsFor ctx e c = do
    v1 ← constructorNamed ctx (Eliminator.family e) c
    let arguments = Constructor.arguments v1
    v2 ← familyNamed ctx (Eliminator.family e)
    if ((list-length (Eliminator.motiveNames e)) == (Inductive.indices v2 + 1)) then (done arguments) else (done (list-map (λ a → record a { shape = NonRecursive }) arguments))

unfoldingBy : (Value → Run Value) → Unfolding → Unfolding
unfoldingBy _ Rigid = Rigid
unfoldingBy f (Unfolds h v) = Unfolds h (do
    v1 ← v
    f v1)
unfoldingBy f (Calculates h _ v _) = Unfolds h (do
    v2 ← v
    f v2)

intervalOf : Fuel → Context → Value → Run Interval
intervalOf none _ _ = stuck
intervalOf (more fuel) ctx (VDim r) = done (restrict (Context.faces ctx) r)
intervalOf (more fuel) ctx (VLazy l) = do
    v1 ← l
    intervalOf fuel ctx v1
intervalOf (more fuel) ctx _ = stuck

meta : Context → Int → Value
meta ctx m = (case map-lookup m (Context.metas ctx) of λ where
    (Just v) → v
    Nothing → VNeutral (NMeta m) Rigid)

actFace : Substitution → Face → List Face
actFace s f = (if list-null s then (f ∷ []) else facesOf (substitute s (faceInterval f)))

actSides : Substitution → (System Line) → System Line
actSides s bs = (if list-null s then bs else list-concatMap (λ (f , b) → list-map (λ g → (g , afterward s b)) (actFace s f)) bs)

unreachable : Value
unreachable = VLazy stuck

lineBy : Context → (Context → Interval → Run Value) → Line
lineBy ctx f = abstracted (Context.level ctx) (VLazy (f (extendDim ctx) (freshDim ctx)))

carrier : Context → Line → Interval → Value
carrier ctx a r = VLam (explicit "x") (carrier-clo a r)

sidesOnFaces : Context → (List Face) → (Context → Interval → Run Value) → System Line
sidesOnFaces ctx fs g = list-map (λ f → (f , lineBy (under ctx f) g)) fs

sidesOn : Context → Interval → (Context → Interval → Run Value) → System Line
sidesOn ctx r f = sidesOnFaces ctx (facesOf (restrict (Context.faces ctx) r)) f

grounded : Context → (System Line) → Value → System Line
grounded ctx bs u = let
      walls = list-foldl (λ r (f , _) → join r (faceInterval f)) zero bs
    in (bs ++ (sidesOn ctx (negate (restrict (Context.faces ctx) walls)) (λ _ _ → done u)))

boundaryEnvironment : (List Level) → (List Value) → (List Value) → (List Interval) → Environment
boundaryEnvironment s ps args dims = record { values = newestFirst (list-map (λ r → VDim r) dims) (newestFirst args (list-reverse ps)) ; levels = s }

expanded : Context → Value → Run Value
expanded ctx (VNumeral d n) = do
    v1 ← familyNamed ctx d
    case Inductive.constructors v1 of λ where
      (z ∷ s ∷ []) → if (n == 0) then (done (VCon d [] (Constructor.name z) [] [] [])) else (done (VCon d [] (Constructor.name s) [] ((VNumeral d (n - 1)) ∷ []) []))
      _ → stuck
expanded ctx v = done v

indicesOf : Eliminator → List Value
indicesOf e = let
      indices = (list-length (Eliminator.motiveNames e) - 1)
    in list-drop (list-length (Eliminator.parameters e) - indices) (Eliminator.parameters e)

hypothesisAt : Int → (List (Int × Shape × Value × Value)) → Maybe Found
hypothesisAt _ [] = Nothing
hypothesisAt l ((k , s , ty , h) ∷ rest) = (if (k == l) then Just (MkFound s ty h) else hypothesisAt l rest)

solvedHead : Context → Neutral → Bool
solvedHead ctx (NMeta m) = map-member m (Context.metas ctx)
solvedHead ctx (NApp m _ _) = solvedHead ctx m
solvedHead ctx (NFst m) = solvedHead ctx m
solvedHead ctx (NSnd m) = solvedHead ctx m
solvedHead ctx (NPApp m _ _ _) = solvedHead ctx m
solvedHead ctx (NElim _ m) = solvedHead ctx m
solvedHead ctx (NUnglue _ m) = solvedHead ctx m
solvedHead ctx _ = False

isEnd : Interval → Bool
isEnd r = (isZero r || isOne r)

outdated : Context → Neutral → Bool
outdated ctx (NVar _) = False
outdated ctx (NConst _ _) = False
outdated ctx (NMeta m) = map-member m (Context.metas ctx)
outdated ctx (NApp m _ _) = outdated ctx m
outdated ctx (NFst m) = outdated ctx m
outdated ctx (NSnd m) = outdated ctx m
outdated ctx (NPApp m _ _ r) = (isEnd (restrict (Context.faces ctx) r) || outdated ctx m)
outdated ctx (NElim _ m) = outdated ctx m
outdated ctx (NTransp _ _ _ _) = True
outdated ctx (NHComp _ _ _) = True
outdated ctx (NUnglue _ _) = True

stale : Context → Neutral → Bool
stale ctx n = ((Context.volatile ctx || not (list-null (Context.faces ctx))) && outdated ctx n)

primitively : Primitive → (List Int) → Run Calculated
primitively Adds (m ∷ n ∷ []) = done (Natural (m + n))
primitively Multiplies (m ∷ n ∷ []) = done (Natural (m * n))
primitively Subtracts (m ∷ n ∷ []) = done (Natural (max 0 (m - n)))
primitively Divides (k ∷ m ∷ n ∷ j ∷ []) = done (Natural (k + (max 0 ((n + m) - j) / (m + 1))))
primitively Remains (k ∷ m ∷ n ∷ j ∷ []) = done (Natural (if (n > j) then (((n - j) - 1) % (m + 1)) else (k + n)))
primitively Compares (m ∷ n ∷ []) = done (Truth (m <= n))
primitively Matches (m ∷ n ∷ []) = done (Truth (m == n))
primitively _ _ = stuck

instantiate : Fuel → Clo → Context → Value → Run Value
at : Fuel → Line → Context → Interval → Run Value
eval : Fuel → Context → Environment → Term → Run Value
eliminatorOf : Fuel → Context → Environment → String → (List Level) → (List Term) → (List String) → Term → (List (String × (List String) × Term)) → Run Eliminator
delayed : Fuel → Context → Environment → Term → Run Value
delayedAll : Fuel → Context → Environment → (List Term) → Run (List Value)
evalDim : Fuel → Context → Environment → Term → Run Interval
evalSides : Fuel → Context → Environment → (List (Term × Term)) → Run (System Line)
evalPieces : Fuel → Context → Environment → (List (Term × Term)) → Run (System Value)
constant : Fuel → Context → String → (List Level) → Run Value
act : Fuel → Context → Substitution → Value → Value
actEnvironment : Fuel → Context → Substitution → Environment → Environment
acted : Fuel → Context → Substitution → Value → Run Value
actPieces : Fuel → Context → Substitution → (System Value) → System Value
actEliminator : Fuel → Context → Substitution → Eliminator → Eliminator
rebuilt : Fuel → Context → Substitution → Neutral → Run Value
whnf : Fuel → Context → Value → Run Value
glueForm : Fuel → Context → Value → Run Value
exposed : Fuel → Context → Value → Run Value
settled : Fuel → Context → Value → Run Value
unfolded : Fuel → Context → Value → Unfolding → Run Value
apply : Fuel → Context → Icit → Value → Value → Run Value
applying : Fuel → Context → Icit → Value → Unfolding → Unfolding
applyAll : Fuel → Context → Value → (List Value) → Run Value
calculated : Fuel → Context → Primitive → Value → (List Value) → Run Value
numeral : Fuel → Context → Value → Run (Maybe (String × Int))
numerals : Fuel → Context → (List Value) → Run (Maybe (String × (List Int)))
call : Fuel → Context → Value → Value → Run Value
first : Fuel → Context → Value → Run Value
second : Fuel → Context → Value → Run Value
pathApply : Fuel → Context → Value → Value → Value → Interval → Run Value
unglue : Fuel → Context → Value → Value → Run Value
mapOf : Fuel → Context → Value → Run Value
proofOf : Fuel → Context → Value → Run Value
boundaryOf : Fuel → Context → String → (List Level) → String → (List Value) → (List Value) → (List Interval) → Run (Maybe Value)
mapSides : Fuel → Context → (Context → Interval → Value → Run Value) → (System Line) → System Line
transport : Fuel → Context → String → Line → Interval → Value → Run Value
transportPair : Fuel → Context → Value → Clo → Interval → Value → Value
transportPath : Fuel → Context → Int → Line → Value → Value → Interval → Value → Interval → Run Value
composition : Fuel → Context → Line → (System Line) → Value → Run Value
arriving : Fuel → Context → Line → (List ((List Int) × Line)) → List ((List Int) × Line)
groundedCompose : Fuel → Context → Value → (System Line) → Value → Run Value
groundedComposition : Fuel → Context → Line → (System Line) → Value → Run Value
filler : Fuel → Context → Line → (System Line) → Value → Interval → Run Value
fill : Fuel → Context → Value → (System Line) → Value → Interval → Run Value
shortened : Fuel → Context → (System Line) → Value → Interval → System Line
compose : Fuel → Context → Value → (System Line) → Value → Run Value
universeFace : Fuel → Context → Line → Value
carrierProof : Fuel → Context → Line → Run Value
composeGlue : Fuel → Context → Value → Value → (System Value) → (System Line) → Value → Value
transportGlue : Fuel → Context → Value → Level → Value → (System Value) → (List Line) → Interval → Value → Run Value
arrival : Fuel → Context → Line → (System Line) → Value → Value
valuesAt : Fuel → (List Line) → Context → Interval → Run (List Value)
transportData : Fuel → Context → String → Line → Interval → Value → String → (List Level) → (List Value) → Run Value
transportFills : Fuel → Context → (Context → Interval → Run (List Value)) → Interval → (List Level) → (List Argument) → (List Value) → (List Line) → List Line
composeData : Fuel → Context → Value → String → (List Level) → (List Value) → (System Line) → Value → Run Value
sidesOfConstructor : Fuel → Context → String → Int → (System Line) → Run (Maybe (System (List Value)))
composeFills : Fuel → Context → (List Level) → (List Value) → (List Argument) → (List Value) → (List (System Line)) → (List Line) → List Line
eliminate : Fuel → Context → Eliminator → Value → Run Value
motiveAt : Fuel → Context → Eliminator → Value → Run Value
eliminatorAt : Fuel → Context → Eliminator → Value → Run Eliminator
branchNamed : Fuel → String → (List Branch) → Substitution → Context → (List Value) → Run Value
inductionHypotheses : Fuel → Context → Eliminator → (List Argument) → (List Value) → Run (List Value)
hypothesesFrom : Fuel → Context → Eliminator → Environment → (List Argument) → (List Value) → Run (List Value)
inductionHypothesis : Fuel → Context → Eliminator → Shape → Value → Value → Run Value
hypothesis : Fuel → Context → Eliminator → Neutral → Run (Maybe Found)
hypothesisType : Fuel → Context → Eliminator → Shape → Value → Value → Run Value
applyClo : Fuel → Clo → Substitution → Context → Value → Run Value
applyLine : Fuel → Line → Substitution → Context → Interval → Run Value
applyMulti : Fuel → Multi → Substitution → Context → (List Value) → Run Value

instantiate none _ _ _ = stuck
instantiate (more fuel) b ctx v = applyClo fuel b [] ctx v

at none _ _ _ = stuck
at (more fuel) b ctx r = applyLine fuel b [] ctx r

eval none _ _ _ = stuck
eval (more fuel) ctx env (Var i) = nth i (Environment.values env)
eval (more fuel) ctx env (Const x s) = constant fuel ctx x (levelsIn env s)
eval (more fuel) ctx env (Meta m) = done (meta ctx m)
eval (more fuel) ctx env (Univ l) = done (VUniv (levelIn env l))
eval (more fuel) ctx env (Numeral d n) = done (VNumeral d n)
eval (more fuel) ctx env (Pi x a b) = do
    v1 ← delayed fuel ctx env a
    done (VPi x v1 (closure env b))
eval (more fuel) ctx env (Lam x b) = done (VLam x (closure env b))
eval (more fuel) ctx env (App i f u) = do
    v2 ← eval fuel ctx env f
    v3 ← delayed fuel ctx env u
    apply fuel ctx i v2 v3
eval (more fuel) ctx env (Sigma x a b) = do
    v4 ← delayed fuel ctx env a
    done (VSigma x v4 (closure env b))
eval (more fuel) ctx env (Tuple a b) = do
    v5 ← delayed fuel ctx env a
    v6 ← delayed fuel ctx env b
    done (VTuple v5 v6)
eval (more fuel) ctx env (Fst u) = do
    v7 ← eval fuel ctx env u
    first fuel ctx v7
eval (more fuel) ctx env (Snd u) = do
    v8 ← eval fuel ctx env u
    second fuel ctx v8
eval (more fuel) ctx env (PathP x a u v) = do
    v9 ← delayed fuel ctx env u
    v10 ← delayed fuel ctx env v
    done (VPathP x (line env a) v9 v10)
eval (more fuel) ctx env (PLam x b) = done (VPLam x (line env b))
eval (more fuel) ctx env (PApp p u v r) = do
    v11 ← eval fuel ctx env p
    v12 ← delayed fuel ctx env u
    v13 ← delayed fuel ctx env v
    v14 ← evalDim fuel ctx env r
    pathApply fuel ctx v11 v12 v13 v14
eval (more fuel) ctx env DimZero = done (VDim zero)
eval (more fuel) ctx env DimOne = done (VDim one)
eval (more fuel) ctx env (DimMeet r s) = do
    v15 ← evalDim fuel ctx env r
    v16 ← evalDim fuel ctx env s
    done (VDim (meet v15 v16))
eval (more fuel) ctx env (DimJoin r s) = do
    v17 ← evalDim fuel ctx env r
    v18 ← evalDim fuel ctx env s
    done (VDim (join v17 v18))
eval (more fuel) ctx env (DimNegate r) = do
    v19 ← evalDim fuel ctx env r
    done (VDim (negate v19))
eval (more fuel) ctx env (Transp x a r u) = do
    v20 ← evalDim fuel ctx env r
    v21 ← delayed fuel ctx env u
    transport fuel ctx x (line env a) v20 v21
eval (more fuel) ctx env (HComp _ a bs u) = do
    v22 ← eval fuel ctx env a
    v23 ← evalSides fuel ctx env bs
    v24 ← delayed fuel ctx env u
    compose fuel ctx v22 v23 v24
eval (more fuel) ctx env (Glue l a bs) = do
    v25 ← delayed fuel ctx env a
    v26 ← evalPieces fuel ctx env bs
    done (VGlue (levelIn env l) v25 v26)
eval (more fuel) ctx env (GlueElement a bs u) = do
    v27 ← eval fuel ctx env a
    v28 ← evalPieces fuel ctx env bs
    v29 ← delayed fuel ctx env u
    done (VGlueElement v27 v28 v29)
eval (more fuel) ctx env (Unglue a u) = do
    v30 ← eval fuel ctx env a
    v31 ← eval fuel ctx env u
    unglue fuel ctx v30 v31
eval (more fuel) ctx env (Data x s ps) = do
    v32 ← delayedAll fuel ctx env ps
    done (VData x (levelsIn env s) v32)
eval (more fuel) ctx env (Con x s c ps args dims) = do
    v33 ← delayedAll fuel ctx env ps
    v34 ← delayedAll fuel ctx env args
    v35 ← list-map! (evalDim fuel ctx env) dims
    done (VCon x (levelsIn env s) c v33 v34 v35)
eval (more fuel) ctx env (Elim x s ps m b bs u) = do
    v36 ← eliminatorOf fuel ctx env x s ps m b bs
    v37 ← eval fuel ctx env u
    eliminate fuel ctx v36 v37
eval (more fuel) ctx env (Let _ _ u b) = do
    v38 ← delayed fuel ctx env u
    eval fuel ctx (bind env v38) b

eliminatorOf none _ _ _ _ _ _ _ _ = stuck
eliminatorOf (more fuel) ctx env x s ps m b bs = do
    v1 ← delayedAll fuel ctx env ps
    done (record { family = x ; levels = levelsIn env s ; parameters = v1 ; motiveNames = m ; motive = multi env b ; branches = list-map (λ (c , xs , k) → (c , xs , multi env k)) bs ; hypotheses = [] })

delayed none _ _ _ = stuck
delayed (more fuel) ctx env (Var i) = nth i (Environment.values env)
delayed (more fuel) ctx env (Univ l) = done (VUniv (levelIn env l))
delayed (more fuel) ctx env (Lam x b) = done (VLam x (closure env b))
delayed (more fuel) ctx env (PLam x b) = done (VPLam x (line env b))
delayed (more fuel) ctx env t = done (VLazy (eval fuel ctx env t))

delayedAll none _ _ _ = stuck
delayedAll (more fuel) ctx env ts = list-map! (delayed fuel ctx env) ts

evalDim none _ _ _ = stuck
evalDim (more fuel) ctx env t = do
    v1 ← eval fuel ctx env t
    intervalOf fuel ctx v1

evalSides none _ _ _ = stuck
evalSides (more fuel) ctx env bs = list-concatMap! (λ (r , u) → do
      v1 ← evalDim fuel ctx env r
      done (onFaces v1 (line env u))) bs

evalPieces none _ _ _ = stuck
evalPieces (more fuel) ctx env bs = list-concatMap! (λ (r , u) → do
      v1 ← evalDim fuel ctx env r
      list-map! (λ f → do
          v2 ← delayed fuel (under ctx f) env u
          done (f , v2)) (facesOf v1)) bs

constant none _ _ _ = stuck
constant (more fuel) ctx x s = case map-lookup x (Context.globals ctx) of λ where
    (Just (Defined faster _ _ b v)) → do
        let value = if list-null s then v else (eval fuel (record ctx { faces = [] }) (record { values = [] ; levels = s }) b)
        done (VNeutral (NConst x s) (case faster of λ where
          (Just p) → Calculates x p value []
          Nothing → Unfolds x value))
    (Just (Assumed _ _)) → done (VNeutral (NConst x s) Rigid)
    _ → stuck

act fuel ctx s v = (if list-null s then v else (case v of λ where
    (VUniv _) → v
    (VNumeral _ _) → v
    (VDim r) → VDim (substitute s r)
    (VNeutral (NVar _) _) → v
    _ → VLazy (acted fuel ctx s v)))

actEnvironment fuel ctx s env = (if list-null s then env else record env { values = list-map (act fuel ctx s) (Environment.values env) })

acted none _ _ _ = stuck
acted (more fuel) ctx s v@(VUniv _) = done v
acted (more fuel) ctx s v@(VNumeral _ _) = done v
acted (more fuel) ctx s (VDim r) = done (VDim (substitute s r))
acted (more fuel) ctx s (VLazy l) = do
    v1 ← l
    acted fuel ctx s v1
acted (more fuel) ctx s (VPi x a b) = done (VPi x (act fuel ctx s a) (afterward s b))
acted (more fuel) ctx s (VLam x b) = done (VLam x (afterward s b))
acted (more fuel) ctx s (VSigma x a b) = done (VSigma x (act fuel ctx s a) (afterward s b))
acted (more fuel) ctx s (VTuple a b) = done (VTuple (act fuel ctx s a) (act fuel ctx s b))
acted (more fuel) ctx s (VPathP x a u w) = done (VPathP x (afterward s a) (act fuel ctx s u) (act fuel ctx s w))
acted (more fuel) ctx s (VPLam x b) = done (VPLam x (afterward s b))
acted (more fuel) ctx s (VGlue l a es) = done (VGlue l (act fuel ctx s a) (actPieces fuel ctx s es))
acted (more fuel) ctx s (VGlueElement t es a) = done (VGlueElement (act fuel ctx s t) (actPieces fuel ctx s es) (act fuel ctx s a))
acted (more fuel) ctx s (VData x k ps) = done (VData x k (list-map (act fuel ctx s) ps))
acted (more fuel) ctx s (VCon x k c ps args dims) = done (VCon x k c (list-map (act fuel ctx s) ps) (list-map (act fuel ctx s) args) (list-map (substitute s) dims))
acted (more fuel) ctx s (VHComp a bs u) = compose fuel ctx (act fuel ctx s a) (actSides s bs) (act fuel ctx s u)
acted (more fuel) ctx s (VNeutral n _) = rebuilt fuel ctx s n

actPieces fuel ctx s es = (if list-null s then es else list-concatMap (λ (f , e) → list-map (λ g → (g , (if consistent g then act fuel (under ctx g) s e else unreachable))) (actFace s f)) es)

actEliminator fuel ctx s e = (if list-null s then e else record e { parameters = list-map (act fuel ctx s) (Eliminator.parameters e) ; motive = afterward s (Eliminator.motive e) ; branches = list-map (λ (c , xs , b) → (c , xs , afterward s b)) (Eliminator.branches e) ; hypotheses = list-map (λ (l , k , ty , h) → (l , k , act fuel ctx s ty , act fuel ctx s h)) (Eliminator.hypotheses e) })

rebuilt none _ _ _ = stuck
rebuilt (more fuel) ctx s n@(NVar _) = done (VNeutral n Rigid)
rebuilt (more fuel) ctx s (NConst x k) = constant fuel ctx x k
rebuilt (more fuel) ctx s (NMeta m) = done (meta ctx m)
rebuilt (more fuel) ctx s (NApp m i u) = do
    v1 ← rebuilt fuel ctx s m
    apply fuel ctx i v1 (act fuel ctx s u)
rebuilt (more fuel) ctx s (NFst m) = do
    v2 ← rebuilt fuel ctx s m
    first fuel ctx v2
rebuilt (more fuel) ctx s (NSnd m) = do
    v3 ← rebuilt fuel ctx s m
    second fuel ctx v3
rebuilt (more fuel) ctx s (NPApp m u v r) = do
    v4 ← rebuilt fuel ctx s m
    pathApply fuel ctx v4 (act fuel ctx s u) (act fuel ctx s v) (substitute s r)
rebuilt (more fuel) ctx s (NElim e m) = do
    v5 ← rebuilt fuel ctx s m
    eliminate fuel ctx (actEliminator fuel ctx s e) v5
rebuilt (more fuel) ctx s (NTransp x a r u) = transport fuel ctx x (afterward s a) (substitute s r) (act fuel ctx s u)
rebuilt (more fuel) ctx s (NHComp a bs u) = compose fuel ctx (act fuel ctx s a) (actSides s bs) (act fuel ctx s u)
rebuilt (more fuel) ctx s (NUnglue t m) = do
    v6 ← rebuilt fuel ctx s m
    unglue fuel ctx (act fuel ctx s t) v6

whnf none _ _ = stuck
whnf (more fuel) ctx v = do
    v1 ← exposed fuel ctx v
    case v1 of λ where
      (VGlue l a es) → case active ctx es of λ where
          (Total e) → do
              v2 ← first fuel ctx e
              whnf fuel ctx v2
          (Partial _) → done (VGlue l a es)
      (VHComp (VUniv k) bs u) → case active ctx bs of λ where
          (Total b) → do
              v3 ← at fuel b ctx one
              whnf fuel ctx v3
          (Partial _) → done (VHComp (VUniv k) bs u)
      w → done w

glueForm none _ _ = stuck
glueForm (more fuel) ctx v = do
    v1 ← exposed fuel ctx v
    case v1 of λ where
      (VHComp (VUniv l) bs u) → done (VGlue l u (list-map (λ (f , b) → (f , universeFace fuel (under ctx f) b)) bs))
      w → done w

exposed none _ _ = stuck
exposed (more fuel) ctx (VLazy l) = do
    v1 ← l
    exposed fuel ctx v1
exposed (more fuel) ctx v@(VNeutral n u) = if stale ctx n then (do
    v2 ← rebuilt fuel ctx [] n
    settled fuel ctx v2) else (unfolded fuel ctx v u)
exposed (more fuel) ctx v@(VGlueElement _ es _) = case active ctx es of λ where
    (Total e) → exposed fuel ctx e
    (Partial _) → done v
exposed (more fuel) ctx v@(VCon x s c ps args (d ∷ ds)) = do
    v3 ← boundaryOf fuel ctx x s c ps args (d ∷ ds)
    case v3 of λ where
      (Just w) → exposed fuel ctx w
      Nothing → done v
exposed (more fuel) ctx v@(VHComp (VUniv _) _ _) = done v
exposed (more fuel) ctx v@(VHComp _ bs _) = case active ctx bs of λ where
    (Total l) → do
        v4 ← at fuel l ctx one
        exposed fuel ctx v4
    (Partial _) → done v
exposed (more fuel) ctx v = done v

settled none _ _ = stuck
settled (more fuel) ctx v@(VNeutral n u) = if solvedHead ctx n then (exposed fuel ctx v) else (unfolded fuel ctx v u)
settled (more fuel) ctx v = exposed fuel ctx v

unfolded none _ _ _ = stuck
unfolded (more fuel) ctx v Rigid = done v
unfolded (more fuel) ctx v (Unfolds h w) = if Context.visible ctx h then (do
    v1 ← w
    exposed fuel ctx v1) else (done v)
unfolded (more fuel) ctx v (Calculates h _ f vs) = if Context.visible ctx h then (do
    v2 ← f
    v3 ← applyAll fuel ctx v2 vs
    exposed fuel ctx v3) else (done v)

apply none _ _ _ _ = stuck
apply (more fuel) ctx i (VLam _ b) u = instantiate fuel b ctx u
apply (more fuel) ctx i (VNeutral n g) u = done (VNeutral (NApp n i u) (applying fuel ctx i u g))
apply (more fuel) ctx i f u = do
    v1 ← exposed fuel ctx f
    case v1 of λ where
      (VLam _ b) → instantiate fuel b ctx u
      (VNeutral n g) → done (VNeutral (NApp n i u) (applying fuel ctx i u g))
      _ → stuck

applying fuel ctx i u (Calculates h p f vs) = let
      args = (vs ++ (u ∷ []))
    in (if ((list-length args) == (arity p)) then Unfolds h (do
    v1 ← f
    calculated fuel ctx p v1 args) else Calculates h p f args)
applying fuel ctx i u g = unfoldingBy (λ v → apply fuel ctx i v u) g

applyAll none _ _ _ = stuck
applyAll (more fuel) ctx f vs = list-foldl! (λ g v → call fuel ctx g v) f vs

calculated none _ _ _ _ = stuck
calculated (more fuel) ctx p f vs = do
    v1 ← numerals fuel ctx vs
    case v1 of λ where
      (Just (d , ns)) → do
          v2 ← primitively p ns
          case v2 of λ where
            (Natural n) → done (VNumeral d n)
            (Truth b) → applyAll fuel ctx f ((VNumeral d (if b then 0 else 1)) ∷ (VNumeral d 0) ∷ [])
      Nothing → applyAll fuel ctx f vs

numeral none _ _ = stuck
numeral (more fuel) ctx v = do
    v1 ← whnf fuel ctx v
    case v1 of λ where
      (VNumeral d n) → done (Just (d , n))
      (VCon d _ _ _ [] _) → done (Just (d , 0))
      (VCon _ _ _ _ (w ∷ []) _) → do
          v2 ← numeral fuel ctx w
          case v2 of λ where
            (Just (d , n)) → done (Just (d , (n + 1)))
            Nothing → done Nothing
      _ → done Nothing

numerals none _ _ = stuck
numerals (more fuel) _ [] = done Nothing
numerals (more fuel) ctx (v ∷ vs) = do
    v1 ← numeral fuel ctx v
    case v1 of λ where
      Nothing → done Nothing
      (Just (d , n)) → case vs of λ where
          [] → done (Just (d , (n ∷ [])))
          _ → do
              v2 ← numerals fuel ctx vs
              case v2 of λ where
                (Just (_ , ns)) → done (Just (d , (n ∷ ns)))
                Nothing → done Nothing

call none _ _ _ = stuck
call (more fuel) ctx f u = apply fuel ctx Explicit f u

first none _ _ = stuck
first (more fuel) ctx (VTuple a _) = done a
first (more fuel) ctx (VNeutral n g) = done (VNeutral (NFst n) (unfoldingBy (first fuel ctx) g))
first (more fuel) ctx p = do
    v1 ← exposed fuel ctx p
    case v1 of λ where
      (VTuple a _) → done a
      (VNeutral n g) → done (VNeutral (NFst n) (unfoldingBy (first fuel ctx) g))
      _ → stuck

second none _ _ = stuck
second (more fuel) ctx (VTuple _ b) = done b
second (more fuel) ctx (VNeutral n g) = done (VNeutral (NSnd n) (unfoldingBy (second fuel ctx) g))
second (more fuel) ctx p = do
    v1 ← exposed fuel ctx p
    case v1 of λ where
      (VTuple _ b) → done b
      (VNeutral n g) → done (VNeutral (NSnd n) (unfoldingBy (second fuel ctx) g))
      _ → stuck

pathApply none _ _ _ _ _ = stuck
pathApply (more fuel) ctx p u v s = do
    let r = restrict (Context.faces ctx) s
    if isZero r then (done u) else (if isOne r then (done v) else (case p of λ where
      (VPLam _ b) → at fuel b ctx r
      (VNeutral n g) → done (VNeutral (NPApp n u v r) (unfoldingBy (λ q → pathApply fuel ctx q u v r) g))
      _ → do
          v1 ← exposed fuel ctx p
          case v1 of λ where
            (VPLam _ b) → at fuel b ctx r
            (VNeutral n g) → done (VNeutral (NPApp n u v r) (unfoldingBy (λ q → pathApply fuel ctx q u v r) g))
            _ → stuck))

unglue none _ _ _ = stuck
unglue (more fuel) ctx t u = do
    v1 ← exposed fuel ctx t
    let ty = v1
    v2 ← glueForm fuel ctx ty
    case v2 of λ where
      (VGlue _ _ es) → case active ctx es of λ where
          (Total e) → do
              v3 ← mapOf fuel ctx e
              call fuel ctx v3 u
          (Partial _) → do
              v4 ← exposed fuel ctx u
              case v4 of λ where
                (VGlueElement _ _ a) → done a
                (VNeutral n g) → done (VNeutral (NUnglue ty n) (unfoldingBy (unglue fuel ctx ty) g))
                _ → stuck
      _ → stuck

mapOf none _ _ = stuck
mapOf (more fuel) ctx e = do
    v1 ← second fuel ctx e
    first fuel ctx v1

proofOf none _ _ = stuck
proofOf (more fuel) ctx e = do
    v1 ← second fuel ctx e
    second fuel ctx v1

boundaryOf none _ _ _ _ _ _ _ = stuck
boundaryOf (more fuel) ctx x s c ps args dims = do
    let env = boundaryEnvironment s ps args dims
    v1 ← constructorNamed ctx x c
    v3 ← list-concatMap! (λ (r , u) → do
        v2 ← evalDim fuel ctx env r
        done (onFaces v2 u)) (Constructor.boundary v1)
    let faces = v3
    case active ctx faces of λ where
      (Total u) → do
          v4 ← eval fuel ctx env u
          done (Just v4)
      (Partial _) → done Nothing

mapSides fuel ctx g bs = list-map (λ (f , b) → (f , lineBy (under ctx f) (λ c j → do
        v1 ← at fuel b c j
        g c j v1))) bs

transport none _ _ _ _ _ = stuck
transport (more fuel) ctx x a s u = do
    let r = restrict (Context.faces ctx) s
    let inner = extendDim ctx
    if isOne r then (done u) else (do
      v1 ← at fuel a inner (freshDim ctx)
      v2 ← whnf fuel inner v1
      case v2 of λ where
        (VUniv _) → done u
        (VPi b dom cod) → done (VLam b (transportFunction (Binder.icit b) (Context.level ctx) dom cod r u))
        (VSigma _ dom cod) → done (transportPair fuel ctx dom cod r u)
        (VPathP y b v w) → done (VPLam y (lineBy ctx (λ c j → transportPath fuel c (Context.level ctx) b v w r u j)))
        (VGlue k b es) → transportGlue fuel ctx (VGlue k b es) k b es [] r u
        (VHComp (VUniv k) bs t) → do
            v3 ← glueForm fuel inner (VHComp (VUniv k) bs t)
            case v3 of λ where
              (VGlue _ b es) → transportGlue fuel ctx (VHComp (VUniv k) bs t) k b es (case active inner bs of λ where
                  (Partial fs) → list-map snd (actSides ((Context.level ctx , one) ∷ []) fs)
                  (Total _) → []) r u
              _ → stuck
        (VData d k ps) → if list-null ps then (done u) else (transportData fuel ctx x a r u d k ps)
        (VNeutral _ _) → done (VNeutral (NTransp x a r u) Rigid)
        _ → stuck)

transportPair fuel ctx dom cod r u = let
      l = Context.level ctx
    in let
      forth = lineBy ctx (λ d k → do
        v1 ← first fuel d u
        transport fuel d "i" (lineBy d (λ e t → done (act fuel e ((l , meet k t) ∷ []) dom))) (join r (negate k)) v1)
    in VTuple (VLazy (at fuel forth ctx one)) (VLazy (do
    v3 ← second fuel ctx u
    transport fuel ctx "i" (lineBy ctx (λ d k → do
        v2 ← at fuel forth d k
        applyClo fuel cod ((l , k) ∷ []) d v2)) r v3))

transportPath none _ _ _ _ _ _ _ _ = stuck
transportPath (more fuel) c l b v w r u j = do
    let here : Context → Run Value
        here = (λ d → pathApply fuel d u (act fuel d ((l , zero) ∷ []) v) (act fuel d ((l , zero) ∷ []) w) j)
    v1 ← here c
    composition fuel c (lineBy c (λ d k → applyLine fuel b ((l , k) ∷ []) d j)) ((sidesOn c r (λ d _ → here d)) ++ ((sidesOn c (negate j) (λ d k → done (act fuel d ((l , k) ∷ []) v))) ++ (sidesOn c j (λ d k → done (act fuel d ((l , k) ∷ []) w))))) v1

composition none _ _ _ _ = stuck
composition (more fuel) ctx a bs u = do
    v1 ← at fuel a ctx one
    v2 ← transport fuel ctx "i" a zero u
    compose fuel ctx v1 (arriving fuel ctx a bs) v2

arriving fuel ctx a = mapSides fuel ctx (λ c j v → transport fuel c "i" (lineBy c (λ d i → at fuel a d (join j i))) j v)

groundedCompose none _ _ _ _ = stuck
groundedCompose (more fuel) ctx a bs u = compose fuel ctx a (grounded ctx bs u) u

groundedComposition none _ _ _ _ = stuck
groundedComposition (more fuel) ctx a bs u = do
    v1 ← at fuel a ctx one
    v2 ← transport fuel ctx "i" a zero u
    groundedCompose fuel ctx v1 (arriving fuel ctx a bs) v2

filler none _ _ _ _ _ = stuck
filler (more fuel) ctx a bs u r = composition fuel ctx (lineBy ctx (λ c s → at fuel a c (meet r s))) (shortened fuel ctx bs u r) u

fill none _ _ _ _ _ = stuck
fill (more fuel) ctx a bs u r = compose fuel ctx a (shortened fuel ctx bs u r) u

shortened fuel ctx bs u r = ((list-map (λ (f , b) → (f , lineBy (under ctx f) (λ c s → at fuel b c (meet r s)))) bs) ++ (sidesOn ctx (negate r) (λ _ _ → done u)))

compose none _ _ _ _ = stuck
compose (more fuel) ctx a system u = do
    v1 ← whnf fuel ctx a
    let ty = v1
    case active ctx system of λ where
      (Total b) → case ty of λ where
          (VUniv k) → done (VHComp (VUniv k) system u)
          _ → at fuel b ctx one
      (Partial bs) → case ty of λ where
          (VPi x _ cod) → done (VLam x (compose-clo u bs x cod))
          (VSigma _ dom cod) → do
              let firsts = mapSides fuel ctx (λ d _ v → first fuel d v) bs
              v4 ← first fuel ctx u
              let base = v4
              done (VTuple (VLazy (compose fuel ctx dom firsts base)) (VLazy (do
                v6 ← second fuel ctx u
                composition fuel ctx (lineBy ctx (λ d r → do
                    v5 ← fill fuel d dom firsts base r
                    instantiate fuel cod d v5)) (mapSides fuel ctx (λ d _ v → second fuel d v) bs) v6)))
          (VPathP x b v w) → done (VPLam x (lineBy ctx (λ c k → do
                v7 ← at fuel b c k
                v8 ← pathApply fuel c u v w k
                compose fuel c v7 ((mapSides fuel c (λ d _ p → pathApply fuel d p v w k) bs) ++ ((sidesOn c (negate k) (λ _ _ → done v)) ++ (sidesOn c k (λ _ _ → done w)))) v8)))
          (VUniv k) → done (VHComp (VUniv k) bs u)
          (VGlue _ b es) → done (composeGlue fuel ctx ty b es bs u)
          (VHComp (VUniv _) _ _) → do
              v9 ← glueForm fuel ctx ty
              case v9 of λ where
                (VGlue _ b es) → done (composeGlue fuel ctx ty b es bs u)
                _ → stuck
          (VData d k ps) → do
              v10 ← familyNamed ctx d
              if Inductive.higher v10 then (done (VHComp ty bs u)) else (composeData fuel ctx ty d k ps bs u)
          (VNeutral _ _) → done (VNeutral (NHComp ty bs u) Rigid)
          _ → stuck

universeFace fuel c b = let
      back = lineBy c (λ d r → at fuel b d (negate r))
    in VTuple (VLazy (at fuel b c one)) (VTuple (carrier c back one) (VLazy (carrierProof fuel c back)))

carrierProof none _ _ = stuck
carrierProof (more fuel) ctx a = do
    v1 ← at fuel a ctx zero
    let start = v1
    v6 ← eval fuel ctx empty identityEquivalence
    v7 ← call fuel ctx v6 start
    v8 ← second fuel ctx v7
    transport fuel ctx "i" (lineBy ctx (λ c r → do
        v2 ← eval fuel c empty provenType
        v3 ← call fuel c v2 start
        v4 ← at fuel a c r
        v5 ← call fuel c v3 v4
        call fuel c v5 (carrier c a r))) zero v8

composeGlue fuel ctx ty b es bs u = let
      glued = list-map (λ (f , e) → (f , VLazy (do
        v1 ← first fuel (under ctx f) e
        compose fuel (under ctx f) v1 bs u))) es
    in let
      images = list-map (λ (f , e) → (f , lineBy (under ctx f) (λ c j → do
          v2 ← mapOf fuel c e
          v3 ← first fuel c e
          v4 ← fill fuel c v3 bs u j
          call fuel c v2 v4))) es
    in VGlueElement ty glued (VLazy (do
    v5 ← unglue fuel ctx ty u
    compose fuel ctx b ((mapSides fuel ctx (λ c _ v → unglue fuel c ty v) bs) ++ images) v5))

transportGlue none _ _ _ _ _ _ _ _ = stuck
transportGlue (more fuel) ctx written k b system lines r u = do
    let l = Context.level ctx
    v1 ← case active (extendDim ctx) system of λ where
      (Partial fs) → done fs
      (Total _) → stuck
    let es = v1
    v2 ← acted fuel ctx ((l , zero) ∷ []) written
    let source = v2
    v3 ← acted fuel ctx ((l , one) ∷ []) (VGlue k b es)
    let target = v3
    v4 ← case target of λ where
      (VGlue _ _ fs) → done fs
      _ → stuck
    let targets = v4
    let result = act fuel ctx ((l , one) ∷ []) b
    let staying = list-dropIf (λ (f , _) → mentions l f) es
    let along : Context → Value → Interval → Run Value
        along = (λ c e k → transport fuel c "i" (lineBy c (λ d t → first fuel d (act fuel d ((l , meet k t) ∷ []) e))) (join r (negate k)) u)
    v5 ← unglue fuel ctx source u
    let start = v5
    let middle = VLazy (groundedComposition fuel ctx (lineBy ctx (λ c k → done (act fuel c ((l , k) ∷ []) b))) ((sidesOn ctx r (λ c k → unglue fuel c (act fuel c ((l , k) ∷ []) written) u)) ++ (list-map (λ (f , e) → (f , lineBy (under ctx f) (λ c k → do
            v6 ← mapOf fuel c (act fuel c ((l , k) ∷ []) e)
            v7 ← along c e k
            call fuel c v6 v7))) staying)) start)
    let lifted : Context → Value → Run Value
        lifted = (λ c e → do
            v8 ← proofOf fuel c e
            v9 ← call fuel c v8 middle
            let contraction = v9
            v10 ← first fuel c contraction
            let center = v10
            let contracted : Context → Value → Interval → Run Value
                contracted = (λ d w j → do
                    let point = VTuple w (VPLam "_" (transportGlue-line middle))
                    v11 ← second fuel d contraction
                    v12 ← call fuel d v11 point
                    pathApply fuel d v12 center point j)
            v13 ← eval fuel c empty fiberType
            v14 ← first fuel c e
            v15 ← call fuel c v13 v14
            v16 ← call fuel c v15 result
            v17 ← mapOf fuel c e
            v18 ← call fuel c v16 v17
            v19 ← call fuel c v18 middle
            let fiber = v19
            groundedCompose fuel c fiber ((sidesOn c r (λ d j → contracted d u j)) ++ (list-map (λ (f , t) → (f , lineBy (under c f) (λ d j → do
                  v20 ← along d t one
                  contracted d v20 j))) staying)) center)
    let carried : Context → Line → Run Value
        carried = (λ c a → done (arrival fuel c (lineBy c (λ d t → at fuel a d (negate t))) ((sidesOn c r (λ _ _ → done u)) ++ (list-map (λ (f , t) → (f , lineBy (under c f) (λ d _ → along d t one))) staying)) middle))
    let lifts = (if list-null lines then list-map (λ (f , e) → (f , VLazy (lifted (under ctx f) e))) targets else list-map (λ ((f , _) , a) → (f , VLazy (carried (under ctx f) a))) (list-zip targets lines))
    let corrections = list-map (λ ((f , e) , (_ , w)) → (f , lineBy (under ctx f) (λ c j → do
            v21 ← second fuel c w
            v22 ← mapOf fuel c e
            v23 ← first fuel c w
            v24 ← call fuel c v22 v23
            pathApply fuel c v21 v24 middle (negate j)))) (list-zip targets lifts)
    v25 ← acted fuel ctx ((l , one) ∷ []) written
    done (VGlueElement v25 (list-map (λ (f , w) → (f , VLazy (first fuel (under ctx f) w))) lifts) (VLazy (groundedCompose fuel ctx result (corrections ++ (sidesOn ctx r (λ _ _ → done middle))) middle)))

arrival fuel ctx a origins end = let
      onward : Context → Interval → Value → Run Value
      onward = (λ c i v → transport fuel c "i" (lineBy c (λ d t → at fuel a d (meet t i))) (negate i) v)
    in let
      homeward = lineBy ctx (λ c i → at fuel a c (negate i))
    in let
      sides = mapSides fuel ctx (λ c i v → onward c (negate i) v) origins
    in let
      start = VLazy (groundedComposition fuel ctx homeward sides end)
    in VTuple start (VPLam "j" (lineBy ctx (λ c j → composition fuel c a ((mapSides fuel c onward origins) ++ ((sidesOn c (negate j) (λ d i → onward d i start)) ++ (sidesOn c j (λ d i → do
        let r = negate i
        groundedComposition fuel d (lineBy d (λ e s → at fuel homeward e (meet r s))) (shortened fuel d sides end r) end)))) start)))

valuesAt none _ _ _ = stuck
valuesAt (more fuel) fs ctx r = list-map! (λ f → at fuel f ctx r) fs

transportData none _ _ _ _ _ _ _ _ = stuck
transportData (more fuel) ctx x a r u d k ps = do
    v1 ← whnf fuel ctx u
    case v1 of λ where
      (VCon _ _ c _ args dims) → do
          v2 ← constructorNamed ctx d c
          let con = v2
          let l = Context.level ctx
          let parametersAt : Context → Interval → Run (List Value)
              parametersAt = (λ c s → done (list-map (act fuel c ((l , s) ∷ [])) ps))
          let fills = transportFills fuel ctx parametersAt r k (Constructor.arguments con) args []
          v3 ← parametersAt ctx one
          v4 ← valuesAt fuel fills ctx one
          let moved = VCon d k c v3 v4 dims
          let environmentAt : Context → Interval → Run Environment
              environmentAt = (λ c s → do
                  v5 ← parametersAt c s
                  v6 ← valuesAt fuel fills c s
                  done (boundaryEnvironment k v5 v6 dims))
          if list-null dims then (done moved) else (do
            v7 ← at fuel a ctx one
            v12 ← list-concatMap! (λ (q , w) → do
                v8 ← environmentAt ctx zero
                v9 ← evalDim fuel ctx v8 q
                done (sidesOn ctx v9 (λ c j → do
                    v10 ← environmentAt c (negate j)
                    v11 ← eval fuel c v10 w
                    transport fuel c x (lineBy c (λ e i → at fuel a e (join i (negate j)))) (join r (negate j)) v11))) (Constructor.boundary con)
            compose fuel ctx v7 ((sidesOn ctx r (λ _ _ → done u)) ++ v12) moved)
      (VHComp _ bs base) → do
          v13 ← at fuel a ctx one
          v14 ← transport fuel ctx x a r base
          compose fuel ctx v13 (mapSides fuel ctx (λ c _ v → transport fuel c x a r v) bs) v14
      (VNeutral _ _) → done (VNeutral (NTransp x a r u) Rigid)
      _ → stuck

transportFills fuel _ _ _ _ [] _ finished = finished
transportFills fuel _ _ _ _ _ [] finished = finished
transportFills fuel ctx parametersAt r k (t ∷ ts) (v ∷ vs) finished = let
      typeAt : Context → Interval → Run Value
      typeAt = (λ c s → do
          v1 ← valuesAt fuel finished c s
          v2 ← parametersAt c s
          eval fuel c (record { values = newestFirst v1 (list-reverse v2) ; levels = k }) (Argument.typ t))
    in let
      next = lineBy ctx (λ c s → transport fuel c "i" (lineBy c (λ d i → typeAt d (meet s i))) (join r (negate s)) v)
    in transportFills fuel ctx parametersAt r k ts vs (finished ++ (next ∷ []))

composeData none _ _ _ _ _ _ _ = stuck
composeData (more fuel) ctx ty d k ps bs u = do
    v1 ← whnf fuel ctx u
    v2 ← expanded ctx v1
    case v2 of λ where
      (VCon _ _ c _ args _) → do
          v3 ← sidesOfConstructor fuel ctx c (list-length args) bs
          case v3 of λ where
            (Just sides) → do
                v4 ← constructorNamed ctx d c
                v6 ← list-generate! (list-length args) (λ n → list-map! (λ (f , vs) → do
                      v5 ← nth n vs
                      done (f , abstracted (Context.level ctx) v5)) sides)
                let fills = composeFills fuel ctx k ps (Constructor.arguments v4) args v6 []
                v7 ← valuesAt fuel fills ctx one
                done (VCon d k c ps v7 [])
            Nothing → done (VNeutral (NHComp ty bs u) Rigid)
      _ → done (VNeutral (NHComp ty bs u) Rigid)

sidesOfConstructor none _ _ _ _ = stuck
sidesOfConstructor (more fuel) _ _ _ [] = done (Just [])
sidesOfConstructor (more fuel) ctx c count ((f , b) ∷ bs) = do
    v1 ← sidesOfConstructor fuel ctx c count bs
    let others = v1
    let inner = extendDim (under ctx f)
    if not (consistent f) then (done (maybeMap (λ rest → ((f , list-replicate count unreachable) ∷ rest)) others)) else (do
      v2 ← at fuel b inner (freshDim ctx)
      v3 ← whnf fuel inner v2
      v4 ← expanded inner v3
      case v4 of λ where
        (VCon _ _ e _ args _) → if (e == c) then (done (maybeMap (λ rest → ((f , args) ∷ rest)) others)) else (done Nothing)
        _ → done Nothing)

composeFills fuel ctx k ps (t ∷ ts) (v ∷ vs) (bs ∷ rest) finished = let
      typeAt = lineBy ctx (λ c s → do
        v1 ← valuesAt fuel finished c s
        eval fuel c (record { values = newestFirst v1 (list-reverse ps) ; levels = k }) (Argument.typ t))
    in let
      next = lineBy ctx (if Argument.dependent t then (λ c s → filler fuel c typeAt bs v s) else (λ c s → do
        v2 ← at fuel typeAt c zero
        fill fuel c v2 bs v s))
    in composeFills fuel ctx k ps ts vs rest (finished ++ (next ∷ []))
composeFills fuel _ _ _ _ _ _ finished = finished

eliminate none _ _ _ = stuck
eliminate (more fuel) ctx e u = do
    v1 ← exposed fuel ctx u
    v2 ← expanded ctx v1
    case v2 of λ where
      (VCon _ _ c ps args dims) → do
          let whole = record e { parameters = ps }
          v3 ← argumentsFor ctx e c
          v4 ← inductionHypotheses fuel ctx whole v3 args
          let hs = v4
          branchNamed fuel c (Eliminator.branches e) [] ctx ((indicesOf whole) ++ (args ++ (hs ++ (list-map (λ r → VDim r) dims))))
      (VHComp ty bs base) → do
          v6 ← eliminate fuel ctx e base
          composition fuel ctx (lineBy ctx (λ c r → do
              v5 ← fill fuel c ty bs base r
              motiveAt fuel c e v5)) (mapSides fuel ctx (λ c _ v → eliminate fuel c e v) bs) v6
      (VNeutral n g) → do
          v7 ← hypothesis fuel ctx e n
          case v7 of λ where
            (Just (MkFound _ _ h)) → done h
            Nothing → done (VNeutral (NElim e n) (unfoldingBy (eliminate fuel ctx e) g))
      _ → stuck

motiveAt none _ _ _ = stuck
motiveAt (more fuel) ctx e u = applyMulti fuel (Eliminator.motive e) [] ctx ((indicesOf e) ++ (u ∷ []))

eliminatorAt none _ _ _ = stuck
eliminatorAt (more fuel) ctx e ty = case Eliminator.motiveNames e of λ where
    (_ ∷ []) → done e
    _ → do
        v1 ← whnf fuel ctx ty
        case v1 of λ where
          (VData _ _ ps) → done (record e { parameters = ps })
          _ → stuck

branchNamed none _ _ _ _ _ = stuck
branchNamed (more fuel) c [] _ _ _ = stuck
branchNamed (more fuel) c ((d , _ , b) ∷ rest) s ctx vs = if (c == d) then (applyMulti fuel b s ctx vs) else (branchNamed fuel c rest s ctx vs)

inductionHypotheses none _ _ _ _ = stuck
inductionHypotheses (more fuel) ctx e ts args = hypothesesFrom fuel ctx e (environmentOf (Eliminator.levels e) (Eliminator.parameters e)) ts args

hypothesesFrom none _ _ _ _ _ = stuck
hypothesesFrom (more fuel) ctx e env (t ∷ ts) (v ∷ vs) = do
    v1 ← hypothesesFrom fuel ctx e (bind env v) ts vs
    let rest = v1
    case Argument.shape t of λ where
      NonRecursive → done rest
      s → do
          v2 ← delayed fuel ctx env (Argument.typ t)
          v3 ← inductionHypothesis fuel ctx e s v2 v
          done (v3 ∷ rest)
hypothesesFrom (more fuel) _ _ _ _ _ = done []

inductionHypothesis none _ _ _ _ _ = stuck
inductionHypothesis (more fuel) ctx e NonRecursive ty v = done v
inductionHypothesis (more fuel) ctx e Recursive ty v = done (VLazy (do
    v1 ← eliminatorAt fuel ctx e ty
    eliminate fuel ctx v1 v))
inductionHypothesis (more fuel) ctx e (RecursivePi t) ty v = do
    v2 ← whnf fuel ctx ty
    case v2 of λ where
      (VPi x _ b) → done (VLam x (inductionHypothesis-clo e v t x b))
      _ → stuck
inductionHypothesis (more fuel) ctx e (RecursivePath t) ty v = do
    v5 ← whnf fuel ctx ty
    case v5 of λ where
      (VPathP x b l r) → done (VPLam x (lineBy ctx (λ c j → do
            v6 ← at fuel b c j
            v7 ← pathApply fuel c v l r j
            inductionHypothesis fuel c e t v6 v7)))
      _ → stuck

hypothesis none _ _ _ = stuck
hypothesis (more fuel) ctx e n = if list-null (Eliminator.hypotheses e) then (done Nothing) else (case n of λ where
    (NVar l) → done (hypothesisAt l (Eliminator.hypotheses e))
    (NApp m i u) → do
        v1 ← hypothesis fuel ctx e m
        case v1 of λ where
          (Just (MkFound (RecursivePi t) ty h)) → do
              v2 ← whnf fuel ctx ty
              case v2 of λ where
                (VPi _ _ b) → do
                    v3 ← instantiate fuel b ctx u
                    v4 ← apply fuel ctx i h u
                    done (Just (MkFound t v3 v4))
                _ → done Nothing
          _ → done Nothing
    (NPApp m l r j) → do
        v5 ← hypothesis fuel ctx e m
        case v5 of λ where
          (Just (MkFound (RecursivePath t) ty h)) → do
              v6 ← whnf fuel ctx ty
              case v6 of λ where
                (VPathP _ b _ _) → do
                    v7 ← at fuel b ctx j
                    v8 ← at fuel b ctx zero
                    v9 ← inductionHypothesis fuel ctx e t v8 l
                    v10 ← at fuel b ctx one
                    v11 ← inductionHypothesis fuel ctx e t v10 r
                    v12 ← pathApply fuel ctx h v9 v11 j
                    done (Just (MkFound t v7 v12))
                _ → done Nothing
          _ → done Nothing
    _ → done Nothing)

hypothesisType none _ _ _ _ _ = stuck
hypothesisType (more fuel) ctx e NonRecursive ty v = done ty
hypothesisType (more fuel) ctx e Recursive ty v = do
    v1 ← eliminatorAt fuel ctx e ty
    motiveAt fuel ctx v1 v
hypothesisType (more fuel) ctx e (RecursivePi t) ty v = do
    v2 ← whnf fuel ctx ty
    case v2 of λ where
      (VPi x a b) → done (VPi x a (hypothesisType-clo e v t x b))
      other → done other
hypothesisType (more fuel) ctx e (RecursivePath t) ty v = do
    v5 ← whnf fuel ctx ty
    case v5 of λ where
      (VPathP x a l r) → do
          v8 ← at fuel a ctx zero
          v9 ← inductionHypothesis fuel ctx e t v8 l
          v10 ← at fuel a ctx one
          v11 ← inductionHypothesis fuel ctx e t v10 r
          done (VPathP x (lineBy ctx (λ c j → do
              v6 ← at fuel a c j
              v7 ← pathApply fuel c v l r j
              hypothesisType fuel c e t v6 v7)) v9 v11)
      other → done other

applyClo none _ _ _ _ = stuck
applyClo (more fuel) (closure env b) s ctx v = eval fuel ctx (bind (actEnvironment fuel ctx s env) v) b
applyClo (more fuel) (transportFunction i l dom cod q u) s c v = do
    let r = substitute s q
    let back = lineBy c (λ d k → transport fuel d "i" (lineBy d (λ e t → done (act fuel e ((l , join k (negate t)) ∷ s) dom))) (join r k) v)
    v2 ← at fuel back c zero
    v3 ← apply fuel c i (act fuel c s u) v2
    transport fuel c "i" (lineBy c (λ d k → do
        v1 ← at fuel back d k
        applyClo fuel cod ((l , k) ∷ s) d v1)) r v3
applyClo (more fuel) (afterward s f) t ctx v = applyClo fuel f (andThen s t) ctx v
applyClo (more fuel) (compose-clo u bs x cod) s c v = do
    v2 ← applyClo fuel cod s c v
    v3 ← apply fuel c (Binder.icit x) (act fuel c s u) v
    compose fuel c v2 (mapSides fuel c (λ d _ w → apply fuel d (Binder.icit x) w v) (actSides s bs)) v3
applyClo (more fuel) (carrier-clo a r) s c v = do
    let q = substitute s r
    transport fuel c "i" (lineBy c (λ d t → applyLine fuel a s d (meet q t))) (negate q) v
applyClo (more fuel) (inductionHypothesis-clo e v t x b) k c w = do
    v3 ← applyClo fuel b k c w
    v4 ← apply fuel c (Binder.icit x) (act fuel c k v) w
    inductionHypothesis fuel c (actEliminator fuel c k e) t v3 v4
applyClo (more fuel) (convertRigid-clo x w) s c v = apply fuel c (Binder.icit x) (act fuel c s w) v
applyClo (more fuel) (convertRigid-clo2 v x) s d w = apply fuel d (Binder.icit x) (act fuel d s v) w
applyClo (more fuel) (partialType-clo a) s c t = do
    v1 ← eval fuel c empty equivalenceType
    v2 ← call fuel c v1 t
    call fuel c v2 (act fuel c s a)
applyClo (more fuel) (hypothesisType-clo e v t x b) s c w = do
    v3 ← applyClo fuel b s c w
    v4 ← apply fuel c (Binder.icit x) (act fuel c s v) w
    hypothesisType fuel c (actEliminator fuel c s e) t v3 v4

applyLine none _ _ _ _ = stuck
applyLine (more fuel) (line env b) s ctx r = eval fuel ctx (bind (actEnvironment fuel ctx s env) (VDim r)) b
applyLine (more fuel) (abstracted l v) s ctx r = done (act fuel ctx ((l , r) ∷ s) v)
applyLine (more fuel) (afterward s f) t ctx v = applyLine fuel f (andThen s t) ctx v
applyLine (more fuel) (transportGlue-line middle) s k _ = done (act fuel k s middle)
applyLine (more fuel) (infer-line a t-env) _ c _ = at fuel (line t-env a) c zero

applyMulti none _ _ _ _ = stuck
applyMulti (more fuel) (multi env b) s ctx vs = eval fuel ctx (record env { values = newestFirst vs (Environment.values (actEnvironment fuel ctx s env)) }) b
applyMulti (more fuel) (afterward s f) t ctx v = applyMulti fuel f (andThen s t) ctx v
