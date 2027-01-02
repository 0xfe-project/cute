module Kernel.Check where

open import Equality using (_≡_; refl; cong)
open import Kernel.Heff
open import Kernel.Conversion
open import Kernel.Equivalence
open import Kernel.Eval
open import Kernel.Interval
open import Kernel.Level
open import Kernel.Syntax
open import Kernel.Value

-- Translated from src/cute/kernel/check.hf by Kernel/translate.py. Do not edit it here.

data Entry : Set where
  Element : Value → Entry
  Dimension : Entry

record Scope : Set where
  field
    ctx : Context
    env : Environment
    entries : List Entry

record Opened : Set where
  field
    scope : Scope
    general : Eliminator
    goal : Value
    boundary : Environment

topScope : Context → Scope
topScope ctx = record { ctx = ctx ; env = empty ; entries = [] }

defining : Scope → Value → Entry → Scope
defining s v e = record s { env = bind (Scope.env s) v ; entries = (e ∷ (Scope.entries s)) }

binding : Scope → Value → Scope
binding s a = defining (record s { ctx = extend (Scope.ctx s) }) (fresh (Scope.ctx s)) (Element a)

bindingDim : Scope → Scope
bindingDim s = defining (record s { ctx = extendDim (Scope.ctx s) }) (VDim (freshDim (Scope.ctx s))) Dimension

underFace : Scope → Face → Scope
underFace s f = record s { ctx = under (Scope.ctx s) f }

onFace : Scope → Face → (Scope → Run Unit) → Run Unit
onFace s f k = case restrictFace (Context.faces (Scope.ctx s)) f of λ where
    Nothing → done unit
    (Just g) → k (underFace s g)

evaluate : Fuel → Scope → Term → Run Value
evaluate fuel s = eval fuel (Scope.ctx s) (Scope.env s)

evaluateDim : Fuel → Scope → Term → Run Interval
evaluateDim fuel s = evalDim fuel (Scope.ctx s) (Scope.env s)

lineIn : Scope → Term → Line
lineIn s = line (Scope.env s)

entryAt : Int → (List Entry) → Run Entry
entryAt _ [] = refused
entryAt i (e ∷ es) = if (i == 0) then (done e) else (entryAt (i - 1) es)

globalNamed : Context → String → Run Global
globalNamed ctx x = case map-lookup x (Context.globals ctx) of λ where
    (Just g) → done g
    Nothing → refused

inductiveNamed : Context → String → Run Inductive
inductiveNamed ctx x = do
    g ← globalNamed ctx x
    case g of λ where
      (Family d) → done d
      _ → refused

numericNamed : Context → String → Run Inductive
numericNamed ctx x = do
    g ← globalNamed ctx x
    case g of λ where
      (Family d) → do
          _ ← require (((Inductive.levels d) == 0) && (((Inductive.level d) == (fixed 0)) && isNumeric d))
          done d
      _ → refused

constructorIn : Inductive → String → Run Constructor
constructorIn d c = case constructorOf c d of λ where
    (Just k) → done k
    Nothing → refused

checkDim : Scope → Term → Run Unit
checkDim s DimZero = done unit
checkDim s DimOne = done unit
checkDim s (DimMeet a b) = do
    _ ← checkDim s a
    checkDim s b
checkDim s (DimJoin a b) = do
    _ ← checkDim s a
    checkDim s b
checkDim s (DimNegate a) = checkDim s a
checkDim s (Var i) = do
    e ← entryAt i (Scope.entries s)
    case e of λ where
      Dimension → done unit
      (Element _) → refused
checkDim s _ = refused

partialType : Level → Value → Value
partialType l a = VSigma (explicit "T") (VUniv l) (partialType-clo a)

compatible-agree : {a : Set} → (Scope → a → a → Run Bool) → a → Scope → a → Run Unit
compatible-agree same x t y = do
    v1 ← same t x y
    if v1 then (done unit) else refused

compatible : {a : Set} → Scope → (Scope → a → a → Run Bool) → (System a) → Run Unit
compatible _ _ [] = done unit
compatible s same ((f , x) ∷ rest) = do
    _ ← each (λ (g , y) → onFace s (mergeFaces f g) (λ t → compatible-agree same x t y)) (list-keepIf (λ (g , _) → consistent (mergeFaces f g)) rest)
    compatible s same rest

sameLines : Fuel → Scope → Line → Line → Run Bool
sameLines fuel s a b = do
    let c = extendDim (Scope.ctx s)
    v1 ← at fuel a c (freshDim (Scope.ctx s))
    v2 ← at fuel b c (freshDim (Scope.ctx s))
    convert fuel c v1 v2

sameHere : Fuel → Scope → Value → Value → Run Bool
sameHere fuel s = convert fuel (Scope.ctx s)

inScope : Scope → Level → Run Unit
inScope s l = do
    _ ← require (((leastOf l) >= 0) && list-all (λ k → (k >= 0)) (offsetsIn l))
    require (list-all (λ v → (if (v < 0) then Context.volatile (Scope.ctx s) else (v < (Context.universes (Scope.ctx s))))) (variablesIn l))

escapes-unknown : Scope → String → Bool
escapes-unknown s x = not (map-member x (Context.globals (Scope.ctx s)))

escapes-outOfScope : Scope → Level → Bool
escapes-outOfScope s l = (not (accepted (inScope s l)))

escapes : Fuel → Scope → Int → Term → Run Bool
escapes fuel s bound = occurs fuel (record { variable-at = (λ k i → ((i < 0) || (i >= ((k + list-length (Scope.entries s)) + bound)))) ; name = (λ x _ → escapes-unknown s x) ; numeral = escapes-unknown s ; eliminated = escapes-unknown s ; level = escapes-outOfScope s ; unsolved = True }) 0

atLevels : Scope → String → Int → (List Level) → Run Unit
atLevels s x count ls = do
    _ ← require ((list-length ls) == count)
    each (inScope s) ls

faceOnly : (System Value) → System Unit
faceOnly es = mapSystem (λ _ → unit) es

checkSystem : Fuel → Scope → Int → (List (Term × Term)) → (Scope → Term → Run Unit) → Run Unit
checkSystem fuel s bound bs side = each (λ (r , w) → do
      _ ← checkDim s r
      _ ← do
        v1 ← escapes fuel s bound w
        require (not v1)
      v2 ← evaluateDim fuel s r
      each (λ f → onFace s f (λ t → side t w)) (solutions v2)) bs

bindIndices-go : Fuel → Eliminator → Scope → (List Term) → (List Value) → Run (Scope × Eliminator)
bindIndices-go fuel e r [] ps = done (r , record e { parameters = ps })
bindIndices-go fuel e r (a ∷ rest) ps = do
    let env = record { values = list-reverse ps ; levels = Eliminator.levels e }
    v1 ← eval fuel (Scope.ctx r) env a
    bindIndices-go fuel e (binding r v1) rest (ps ++ ((fresh (Scope.ctx r)) ∷ []))

bindIndices : Fuel → Scope → Inductive → Eliminator → Run (Scope × Eliminator)
bindIndices fuel s d e = do
    let uniform = (list-length (Inductive.parameters d) - (list-length (Eliminator.motiveNames e) - 1))
    bindIndices-go fuel e s (list-map snd (list-drop uniform (Inductive.parameters d))) (list-take uniform (Eliminator.parameters e))

bindArguments : Fuel → Scope → Environment → (List Argument) → (List (Value × Value)) → Run (Scope × (List (Value × Value)))
bindArguments fuel s _ [] finished = done (s , list-reverse finished)
bindArguments fuel s env (a ∷ rest) finished = do
    v1 ← eval fuel (Scope.ctx s) env (Argument.typ a)
    let ty = v1
    let v = fresh (Scope.ctx s)
    bindArguments fuel (binding s ty) (bind env v) rest ((ty , v) ∷ finished)

variableLevel : Value → Run Int
variableLevel (VNeutral (NVar l) _) = done l
variableLevel _ = stuck

bindHypotheses : Fuel → Scope → Eliminator → (List (Argument × (Value × Value))) → Run (Scope × (List (Int × Shape × Value × Value)))
bindHypotheses fuel s e [] = done (s , Eliminator.hypotheses e)
bindHypotheses fuel s e ((a , (ty , v)) ∷ rest) = case Argument.shape a of λ where
    NonRecursive → bindHypotheses fuel s e rest
    shape → do
        let h = fresh (Scope.ctx s)
        v1 ← hypothesisType fuel (Scope.ctx s) e shape ty v
        v2 ← variableLevel v
        bindHypotheses fuel (binding s v1) (record e { hypotheses = ((v2 , shape , ty , h) ∷ (Eliminator.hypotheses e)) }) rest

openBranch : Fuel → Scope → Inductive → Eliminator → Constructor → Run Opened
openBranch fuel s d given c = do
    v1 ← bindIndices fuel s d given
    let (indexed , e) = v1
    v2 ← argumentsFor (Scope.ctx s) e (Constructor.name c)
    v3 ← bindArguments fuel indexed (record { values = list-reverse (Eliminator.parameters e) ; levels = Eliminator.levels e }) v2 []
    let (inner , args) = v3
    v4 ← argumentsFor (Scope.ctx s) e (Constructor.name c)
    v5 ← bindHypotheses fuel inner e (list-zip v4 args)
    let (known , hyps) = v5
    let whole = list-foldl (λ r _ → bindingDim r) known (Constructor.dimensions c)
    let values = list-map (λ (_ , v) → v) args
    let dims = list-generate (list-length (Constructor.dimensions c)) (λ n → dimension (Context.level (Scope.ctx known) + n))
    v6 ← motiveAt fuel (Scope.ctx whole) e (VCon (Eliminator.family e) (Eliminator.levels e) (Constructor.name c) (Eliminator.parameters e) values dims)
    done (record { scope = whole ; general = record e { hypotheses = hyps } ; goal = v6 ; boundary = boundaryEnvironment (Eliminator.levels e) (Eliminator.parameters e) values dims })

universeOf : Fuel → Scope → Term → Run Level
infer : Fuel → Scope → Term → Run Value
checkLet : Fuel → Scope → Term → Term → Run Scope
inferFormer : Fuel → Scope → Term → Term → Run Value
checkTelescope : Fuel → Scope → Environment → (List Term) → (List Term) → Run Environment
check : Fuel → Scope → Term → Value → Run Unit
check-otherwise : Fuel → Scope → Term → Value → Run Unit
checkBranches : Fuel → Scope → Inductive → Eliminator → (List Constructor) → (List (String × (List String) × Term)) → Run Unit
checkBranch : Fuel → Scope → Inductive → Eliminator → Constructor → (List String) → Term → Run Unit

universeOf none _ _ = stuck
universeOf (more fuel) s t = do
    ty ← infer fuel s t
    v1 ← whnf fuel (Scope.ctx s) ty
    case v1 of λ where
      (VUniv l) → done l
      _ → refused

infer none _ _ = stuck
infer (more fuel) s (Var i) = do
    e ← entryAt i (Scope.entries s)
    case e of λ where
      (Element a) → done a
      Dimension → refused
infer (more fuel) s (Const x k) = do
    g ← globalNamed (Scope.ctx s) x
    let at : Term → Run Value
        at = eval fuel (Scope.ctx s) (record { values = [] ; levels = k })
    case g of λ where
      (Defined _ count ty _ _) → do
          _ ← atLevels s x count k
          v1 ← at ty
          done v1
      (Assumed count ty) → do
          _ ← atLevels s x count k
          v2 ← at ty
          done v2
      (Family _) → refused
infer (more fuel) s (Meta _) = refused
infer (more fuel) s (Univ l) = do
    _ ← inScope s l
    done (VUniv (raised 1 l))
infer (more fuel) s (Numeral x n) = do
    _ ← numericNamed (Scope.ctx s) x
    _ ← require (n >= 0)
    done (VData x [] [])
infer (more fuel) s (Pi _ a b) = inferFormer fuel s a b
infer (more fuel) s (Sigma _ a b) = inferFormer fuel s a b
infer (more fuel) s (App i f u) = do
    ty ← infer fuel s f
    v3 ← whnf fuel (Scope.ctx s) ty
    case v3 of λ where
      (VPi _ a b) → do
          _ ← check fuel s u a
          v4 ← evaluate fuel s u
          v5 ← applyClo fuel b [] (Scope.ctx s) v4
          done v5
      _ → refused
infer (more fuel) s (Fst u) = do
    ty ← infer fuel s u
    v6 ← whnf fuel (Scope.ctx s) ty
    case v6 of λ where
      (VSigma _ a _) → done a
      _ → refused
infer (more fuel) s (Snd u) = do
    ty ← infer fuel s u
    v7 ← whnf fuel (Scope.ctx s) ty
    case v7 of λ where
      (VSigma _ _ b) → do
          v8 ← evaluate fuel s u
          v9 ← first fuel (Scope.ctx s) v8
          v10 ← applyClo fuel b [] (Scope.ctx s) v9
          done v10
      _ → refused
infer (more fuel) s (PathP _ a u v) = do
    l ← universeOf fuel (bindingDim s) a
    _ ← do
      v11 ← at fuel (lineIn s a) (Scope.ctx s) zero
      check fuel s u v11
    _ ← do
      v12 ← at fuel (lineIn s a) (Scope.ctx s) one
      check fuel s v v12
    done (VUniv l)
infer (more fuel) s (PApp p u v r) = do
    ty ← infer fuel s p
    _ ← checkDim s r
    v13 ← whnf fuel (Scope.ctx s) ty
    case v13 of λ where
      (VPathP _ a l m) → do
          _ ← do
            v14 ← applyLine fuel a [] (Scope.ctx s) zero
            check fuel s u v14
          _ ← do
            v15 ← applyLine fuel a [] (Scope.ctx s) one
            check fuel s v v15
          _ ← do
            v16 ← evaluate fuel s u
            v17 ← convert fuel (Scope.ctx s) v16 l
            require v17
          _ ← do
            v18 ← evaluate fuel s v
            v19 ← convert fuel (Scope.ctx s) v18 m
            require v19
          v20 ← evaluateDim fuel s r
          v21 ← applyLine fuel a [] (Scope.ctx s) v20
          done v21
      _ → refused
infer (more fuel) s (Transp _ a r u) = do
    l ← universeOf fuel (bindingDim s) a
    _ ← checkDim s r
    _ ← do
      v22 ← evaluateDim fuel s r
      each (λ f → onFace s f (λ t → do
            v23 ← sameLines fuel t (lineIn t a) (infer-line a (Scope.env t))
            if v23 then (done unit) else refused)) (solutions v22)
    _ ← do
      v24 ← at fuel (lineIn s a) (Scope.ctx s) zero
      check fuel s u v24
    v25 ← at fuel (lineIn s a) (Scope.ctx s) one
    done v25
infer (more fuel) s (HComp _ a bs u) = do
    l ← universeOf fuel s a
    v26 ← evaluate fuel s a
    let ty = v26
    _ ← check fuel s u ty
    v27 ← evaluate fuel s u
    let base = v27
    _ ← checkSystem fuel s 1 bs (λ r w → do
        _ ← check fuel (bindingDim r) w ty
        v28 ← at fuel (lineIn r w) (Scope.ctx r) zero
        v29 ← convert fuel (Scope.ctx r) v28 base
        require v29)
    _ ← do
      v30 ← evalSides fuel (Scope.ctx s) (Scope.env s) bs
      compatible s (sameLines fuel) v30
    done ty
infer (more fuel) s (Glue l a bs) = do
    _ ← inScope s l
    base ← universeOf fuel s a
    _ ← require (fitsIn base l)
    v31 ← evaluate fuel s a
    let ty = partialType l v31
    _ ← checkSystem fuel s 0 bs (λ r w → check fuel r w ty)
    _ ← do
      v32 ← evalPieces fuel (Scope.ctx s) (Scope.env s) bs
      compatible s (sameHere fuel) v32
    done (VUniv l)
infer (more fuel) s (GlueElement a bs u) = do
    l ← universeOf fuel s a
    v33 ← evaluate fuel s a
    let ty = v33
    v34 ← glueForm fuel (Scope.ctx s) ty
    let glue = v34
    case glue of λ where
      (VGlue _ b es) → do
          _ ← check fuel s u b
          v35 ← evaluate fuel s u
          let base = v35
          _ ← checkSystem fuel s 0 bs (λ r w → do
              _ ← check fuel r w ty
              v36 ← evaluate fuel r w
              v37 ← unglue fuel (Scope.ctx r) glue v36
              v38 ← convert fuel (Scope.ctx r) v37 base
              require v38)
          v39 ← evalPieces fuel (Scope.ctx s) (Scope.env s) bs
          let sides = v39
          _ ← do
            v40 ← sameSystem (Scope.ctx s) (λ _ _ _ → done True) (faceOnly es) (faceOnly sides)
            require v40
          _ ← compatible s (sameHere fuel) sides
          done ty
      _ → refused
infer (more fuel) s (Unglue (Glue l b bs) u) = do
    _ ← universeOf fuel s (Glue l b bs)
    _ ← do
      v41 ← evaluate fuel s (Glue l b bs)
      check fuel s u v41
    v42 ← evaluate fuel s b
    done v42
infer (more fuel) s (Unglue (HComp x a bs b) u) = do
    _ ← universeOf fuel s (HComp x a bs b)
    _ ← do
      v43 ← evaluate fuel s (HComp x a bs b)
      check fuel s u v43
    v44 ← evaluate fuel s b
    done v44
infer (more fuel) s (Unglue _ _) = refused
infer (more fuel) s (Data x k ps) = do
    d ← inductiveNamed (Scope.ctx s) x
    _ ← atLevels s x (Inductive.levels d) k
    vs ← checkTelescope fuel s (record { values = [] ; levels = k }) (list-map snd (Inductive.parameters d)) ps
    done (VUniv (levelIn (record { values = [] ; levels = k }) (Inductive.level d)))
infer (more fuel) s (Con x k c ps args dims) = do
    d ← inductiveNamed (Scope.ctx s) x
    con ← constructorIn d c
    _ ← atLevels s x (Inductive.levels d) k
    env ← checkTelescope fuel s (record { values = [] ; levels = k }) (list-map snd (Inductive.parameters d)) ps
    _ ← checkTelescope fuel s env (list-map (λ a → Argument.typ a) (Constructor.arguments con)) args
    _ ← require ((list-length dims) == (list-length (Constructor.dimensions con)))
    _ ← each (checkDim s) dims
    v45 ← delayedAll fuel (Scope.ctx s) (Scope.env s) ps
    done (VData x k v45)
infer (more fuel) s (Elim x k ps m b bs u) = do
    d ← inductiveNamed (Scope.ctx s) x
    _ ← atLevels s x (Inductive.levels d) k
    _ ← checkTelescope fuel s (record { values = [] ; levels = k }) (list-map snd (Inductive.parameters d)) ps
    v46 ← delayedAll fuel (Scope.ctx s) (Scope.env s) ps
    let family = VData x k v46
    _ ← require (((list-length m) == (Inductive.indices d + 1)) || ((list-length m) == 1))
    v47 ← eliminatorOf fuel (Scope.ctx s) (Scope.env s) x k ps m b bs
    let e = v47
    v48 ← bindIndices fuel s d e
    let (inner , general) = v48
    _ ← universeOf fuel (binding inner (VData x k (Eliminator.parameters general))) b
    _ ← checkBranches fuel s d e (Inductive.constructors d) bs
    _ ← check fuel s u family
    v49 ← evaluate fuel s u
    v50 ← motiveAt fuel (Scope.ctx s) e v49
    done v50
infer (more fuel) s (Let _ a u b) = do
    inner ← checkLet fuel s a u
    infer fuel inner b
infer (more fuel) s (Lam _ _) = refused
infer (more fuel) s (Tuple _ _) = refused
infer (more fuel) s (PLam _ _) = refused
infer (more fuel) s _ = refused

checkLet none _ _ _ = stuck
checkLet (more fuel) s a u = do
    _ ← universeOf fuel s a
    v1 ← evaluate fuel s a
    let ty = v1
    _ ← check fuel s u ty
    v2 ← delayed fuel (Scope.ctx s) (Scope.env s) u
    done (defining s v2 (Element ty))

inferFormer none _ _ _ = stuck
inferFormer (more fuel) s a b = do
    l ← universeOf fuel s a
    k ← do
      v1 ← evaluate fuel s a
      universeOf fuel (binding s v1) b
    done (VUniv (highest l k))

checkTelescope none _ _ _ _ = stuck
checkTelescope (more fuel) _ env [] [] = done env
checkTelescope (more fuel) s env (a ∷ rest) (u ∷ us) = do
    _ ← do
      v1 ← eval fuel (Scope.ctx s) env a
      check fuel s u v1
    v2 ← delayed fuel (Scope.ctx s) (Scope.env s) u
    checkTelescope fuel s (bind env v2) rest us
checkTelescope (more fuel) _ _ _ _ = refused

check none _ _ _ = stuck
check (more fuel) s (Lam _ b) ty = do
    v1 ← whnf fuel (Scope.ctx s) ty
    case v1 of λ where
      (VPi _ a cod) → do
          v2 ← applyClo fuel cod [] (extend (Scope.ctx s)) (fresh (Scope.ctx s))
          check fuel (binding s a) b v2
      other → refused
check (more fuel) s (Tuple u v) ty = do
    v3 ← whnf fuel (Scope.ctx s) ty
    case v3 of λ where
      (VSigma _ a b) → do
          _ ← check fuel s u a
          v4 ← evaluate fuel s u
          v5 ← applyClo fuel b [] (Scope.ctx s) v4
          check fuel s v v5
      other → refused
check (more fuel) s (PLam _ b) ty = do
    v6 ← whnf fuel (Scope.ctx s) ty
    case v6 of λ where
      (VPathP _ a u v) → do
          _ ← do
            v7 ← applyLine fuel a [] (extendDim (Scope.ctx s)) (freshDim (Scope.ctx s))
            check fuel (bindingDim s) b v7
          _ ← do
            v8 ← at fuel (lineIn s b) (Scope.ctx s) zero
            v9 ← convert fuel (Scope.ctx s) v8 u
            require v9
          v10 ← at fuel (lineIn s b) (Scope.ctx s) one
          v11 ← convert fuel (Scope.ctx s) v10 v
          require v11
      other → refused
check (more fuel) s (Let _ a u b) ty = do
    inner ← checkLet fuel s a u
    check fuel inner b ty
check (more fuel) s t ty = check-otherwise fuel s t ty

check-otherwise none _ _ _ = stuck
check-otherwise (more fuel) s t ty = do
    got ← infer fuel s t
    v1 ← convert fuel (Scope.ctx s) got ty
    if v1 then (done unit) else (do
      v2 ← whnf fuel (Scope.ctx s) got
      v3 ← whnf fuel (Scope.ctx s) ty
      case (v2 , v3) of λ where
        ((VUniv _) , (VUniv _)) → refused
        _ → refused)

checkBranches none _ _ _ _ _ = stuck
checkBranches (more fuel) _ _ _ [] [] = done unit
checkBranches (more fuel) s d e (c ∷ cs) ((x , names , b) ∷ bs) = do
    _ ← require ((Constructor.name c) == x)
    _ ← checkBranch fuel s d e c names b
    checkBranches fuel s d e cs bs
checkBranches (more fuel) _ _ _ _ _ = refused

checkBranch none _ _ _ _ _ _ = stuck
checkBranch (more fuel) s d given c names b = do
    v1 ← openBranch fuel s d given c
    let opened = v1
    let whole = Opened.scope opened
    _ ← require ((list-length names) == (list-length (Scope.entries whole) - list-length (Scope.entries s)))
    _ ← check fuel whole b (Opened.goal opened)
    each (λ (r , w) → do
        v2 ← evalDim fuel (Scope.ctx whole) (Opened.boundary opened) r
        each (λ f → onFace whole f (λ t → do
              v3 ← evaluate fuel t b
              v4 ← eval fuel (Scope.ctx t) (Opened.boundary opened) w
              v5 ← eliminate fuel (Scope.ctx t) (Opened.general opened) v4
              v6 ← convert fuel (Scope.ctx t) v3 v5
              if v6 then (done unit) else refused)) (solutions v2)) (Constructor.boundary c)

uniformIn-agreeing : Int → Int → (List Term) → Int → Int
uniformIn-agreeing count k [] n = n
uniformIn-agreeing count k (p ∷ ps) n = (case p of λ where
    (Var i) → (if (i == (((k + count) - 1) - n)) then uniformIn-agreeing count k ps (n + 1) else n)
    _ → n)

uniformIn : String → Int → Int → Term → Int
uniformIn x count k (Data y _ ps) = (if (y == x) then uniformIn-agreeing count k ps 0 else count)
uniformIn x count k (Pi _ _ b) = uniformIn x count (k + 1) b
uniformIn x count k (PathP _ a _ _) = uniformIn x count (k + 1) a
uniformIn x count k _ = count

uniformParameters : Inductive → Run Int
uniformParameters d = do
    let count = list-length (Inductive.parameters d)
    let inConstructor : Constructor → Run (List Int)
        inConstructor = (λ c → done (list-map (λ (n , a) → uniformIn (Inductive.name d) count n (Argument.typ a)) (list-indexed (Constructor.arguments c))))
    v1 ← list-concatMap! inConstructor (Inductive.constructors d)
    done (list-foldl min count v1)

shapeOf : Fuel → Inductive → Term → Run Shape
shapeOf none _ _ = stuck
shapeOf (more fuel) d t = do
    let x = Inductive.name d
    v1 ← mentionsName fuel x t
    if not v1 then (done NonRecursive) else (case t of λ where
      (Data y s ps) → do
          _ ← do
            v3 ← if (y == x) then (if (s == (identity (Inductive.levels d))) then (do
              v2 ← list-any! (mentionsName fuel x) ps
              done (not v2)) else done False) else done False
            require v3
          done Recursive
      (Pi _ a b) → do
          _ ← do
            v4 ← mentionsName fuel x a
            require (not v4)
          r ← shapeOf fuel d b
          done (RecursivePi r)
      (PathP _ a _ _) → do
          r ← shapeOf fuel d a
          _ ← require (r /= NonRecursive)
          done (RecursivePath r)
      _ → refused)

checkParameters : Fuel → Scope → (List (Binder × Term)) → Run Scope
checkParameters fuel s [] = done s
checkParameters fuel s ((_ , a) ∷ rest) = do
    _ ← universeOf fuel s a
    v1 ← evaluate fuel s a
    checkParameters fuel (binding s v1) rest

withGlobal : Context → String → Global → Context
withGlobal ctx x g = record ctx { globals = map-insert x g (Context.globals ctx) }

checkArguments : Fuel → Scope → Inductive → Int → (List Argument) → Run (Scope × (List Argument))
checkArguments fuel s _ _ [] = done (s , [])
checkArguments fuel s d n (a ∷ rest) = do
    l ← universeOf fuel s (Argument.typ a)
    _ ← require (fitsIn l (Inductive.level d))
    _ ← do
      v1 ← eliminatesOrInstantiates fuel d (Argument.typ a)
      require (not v1)
    shape ← shapeOf fuel d (Argument.typ a)
    v2 ← mentionsBelow fuel n (Argument.typ a)
    let kept = record a { shape = shape ; dependent = v2 }
    (inner , others) ← do
      v3 ← evaluate fuel s (Argument.typ a)
      checkArguments fuel (binding s v3) d (n + 1) rest
    done (inner , (kept ∷ others))

checkConstructor : Fuel → Scope → Inductive → Constructor → Run Constructor
checkConstructor fuel s d c = do
    (inner , args) ← checkArguments fuel s d 0 (Constructor.arguments c)
    let whole = list-foldl (λ r _ → bindingDim r) inner (Constructor.dimensions c)
    _ ← require (not (list-null (Constructor.dimensions c) && not (list-null (Constructor.boundary c))))
    _ ← do
      v2 ← list-all! (λ (_ , w) → do
          v1 ← eliminatesOrInstantiates fuel d w
          done (not v1)) (Constructor.boundary c)
      require v2
    let family = VData (Inductive.name d) (identity (Inductive.levels d)) (list-reverse (Environment.values (Scope.env s)))
    _ ← checkSystem fuel whole 0 (Constructor.boundary c) (λ r w → check fuel r w family)
    _ ← do
      v3 ← evalPieces fuel (Scope.ctx whole) (Scope.env whole) (Constructor.boundary c)
      compatible whole (sameHere fuel) v3
    done (record c { arguments = args })

checkConstructors : Fuel → Context → Inductive → (List Constructor) → (List Constructor) → Run Inductive
checkConstructors fuel ctx d [] finished = done (record d { constructors = finished })
checkConstructors fuel ctx d (c ∷ rest) finished = do
    _ ← require (list-all (λ k → ((Constructor.name k) /= (Constructor.name c))) finished)
    let soFar = record d { constructors = finished }
    s ← checkParameters fuel (topScope (withGlobal (record ctx { universes = Inductive.levels d }) (Inductive.name d) (Family soFar))) (Inductive.parameters d)
    kept ← checkConstructor fuel s d c
    checkConstructors fuel ctx d rest (finished ++ (kept ∷ []))

equations-successorOf : (List Constructor) → Run String
equations-successorOf (_ ∷ s ∷ []) = done (Constructor.name s)
equations-successorOf _ = stuck

equations : Fuel → Context → Inductive → ((List Value) → Run (Maybe Value)) → Primitive → ((List Value) → Run Value) → Run Unit
equations fuel ctx d named p f = do
    let v : Int → Run Value
        v = (λ n → done (VNeutral (NVar (Context.level ctx + n)) Rigid))
    let zeroth = VNumeral (Inductive.name d) 0
    let next : Value → Run Value
        next = (λ w → do
            v1 ← equations-successorOf (Inductive.constructors d)
            done (VCon (Inductive.name d) [] v1 [] (w ∷ []) []))
    let inner = record ctx { level = (Context.level ctx + arity p) }
    let holds : String → Value → Value → Run Unit
        holds = (λ what a b → do
            v2 ← convert fuel inner a b
            require v2)
    v3 ← v 0
    let k = v3
    v4 ← v 1
    let m = v4
    v5 ← v 2
    let n = v5
    v6 ← v 3
    let j = v6
    case p of λ where
      Adds → do
          _ ← do
            v7 ← f (zeroth ∷ m ∷ [])
            holds ("at zero") v7 m
          v8 ← next k
          v9 ← f (v8 ∷ m ∷ [])
          v10 ← f (k ∷ m ∷ [])
          v11 ← next v10
          holds ("at a successor") v9 v11
      Multiplies → do
          _ ← do
            v12 ← f (zeroth ∷ m ∷ [])
            holds ("at zero") v12 zeroth
          v13 ← f (k ∷ m ∷ [])
          v14 ← named (m ∷ v13 ∷ [])
          case v14 of λ where
            (Just sum) → do
                v15 ← next k
                v16 ← f (v15 ∷ m ∷ [])
                holds ("at a successor") v16 sum
            Nothing → refused
      Subtracts → do
          _ ← do
            v17 ← f (zeroth ∷ zeroth ∷ [])
            holds ("zero from zero") v17 zeroth
          _ ← do
            v18 ← next k
            v19 ← f (v18 ∷ zeroth ∷ [])
            v20 ← next k
            holds ("zero from a successor") v19 v20
          _ ← do
            v21 ← next m
            v22 ← f (zeroth ∷ v21 ∷ [])
            holds ("from zero") v22 zeroth
          v23 ← next k
          v24 ← next m
          v25 ← f (v23 ∷ v24 ∷ [])
          v26 ← f (k ∷ m ∷ [])
          holds ("of successors") v25 v26
      Compares → do
          _ ← do
            v27 ← f (zeroth ∷ m ∷ [])
            v28 ← f (zeroth ∷ zeroth ∷ [])
            holds ("at zero") v27 v28
          _ ← do
            v29 ← next k
            v30 ← f (v29 ∷ zeroth ∷ [])
            v31 ← next zeroth
            v32 ← f (v31 ∷ zeroth ∷ [])
            holds ("of a successor to zero") v30 v32
          v33 ← next k
          v34 ← next m
          v35 ← f (v33 ∷ v34 ∷ [])
          v36 ← f (k ∷ m ∷ [])
          holds ("of successors") v35 v36
      Matches → do
          _ ← do
            v37 ← next m
            v38 ← f (zeroth ∷ v37 ∷ [])
            v39 ← next zeroth
            v40 ← f (v39 ∷ zeroth ∷ [])
            holds ("of zero to a successor") v38 v40
          _ ← do
            v41 ← next k
            v42 ← f (v41 ∷ zeroth ∷ [])
            v43 ← next zeroth
            v44 ← f (v43 ∷ zeroth ∷ [])
            holds ("of a successor to zero") v42 v44
          v45 ← next k
          v46 ← next m
          v47 ← f (v45 ∷ v46 ∷ [])
          v48 ← f (k ∷ m ∷ [])
          holds ("of successors") v47 v48
      Divides → do
          _ ← do
            v49 ← f (k ∷ m ∷ zeroth ∷ j ∷ [])
            holds ("at the end") v49 k
          _ ← do
            v50 ← next n
            v51 ← f (k ∷ m ∷ v50 ∷ zeroth ∷ [])
            v52 ← next k
            v53 ← f (v52 ∷ m ∷ n ∷ m ∷ [])
            holds ("at a step") v51 v53
          v54 ← next n
          v55 ← next j
          v56 ← f (k ∷ m ∷ v54 ∷ v55 ∷ [])
          v57 ← f (k ∷ m ∷ n ∷ j ∷ [])
          holds ("between steps") v56 v57
      Remains → do
          _ ← do
            v58 ← f (k ∷ m ∷ zeroth ∷ j ∷ [])
            holds ("at the end") v58 k
          _ ← do
            v59 ← next n
            v60 ← f (k ∷ m ∷ v59 ∷ zeroth ∷ [])
            v61 ← f (zeroth ∷ m ∷ n ∷ m ∷ [])
            holds ("at a step") v60 v61
          v62 ← next n
          v63 ← next j
          v64 ← f (k ∷ m ∷ v62 ∷ v63 ∷ [])
          v65 ← next k
          v66 ← f (v65 ∷ m ∷ n ∷ j ∷ [])
          holds ("between steps") v64 v66

accelerate-truthful : Primitive → Bool
accelerate-truthful p = ((p == Compares) || (p == Matches))

accelerate-domains : Fuel → Context → Int → Value → (Maybe Inductive) → Run (Inductive × Value)
accelerate-domains none _ _ _ _ = stuck
accelerate-domains (more fuel) c 0 ty (Just d) = do
    v1 ← whnf fuel c ty
    done (d , v1)
accelerate-domains (more fuel) c n ty known = do
    v2 ← whnf fuel c ty
    case v2 of λ where
      (VPi _ a b) → do
          v3 ← whnf fuel c a
          case v3 of λ where
            (VData y _ []) → do
                d ← numericNamed c y
                _ ← case known of λ where
                  (Just e) → require ((Inductive.name e) == (Inductive.name d))
                  Nothing → done unit
                v4 ← instantiate fuel b (extend c) (fresh c)
                accelerate-domains fuel (extend c) (n - 1) v4 (Just d)
            _ → refused
      _ → refused

accelerate-addition-adds : String → (String × Global) → Bool
accelerate-addition-adds d (_ , g) = (case g of λ where
    (Defined (Just Adds) _ (Pi _ (Data y _ _) _) _ _) → (y == d)
    _ → False)

accelerate-addition : Fuel → Context → String → (List Value) → Run (Maybe Value)
accelerate-addition fuel ctx d vs = case list-find (accelerate-addition-adds d) (map-toList (Context.globals ctx)) of λ where
    (Just (y , _)) → do
        v1 ← eval fuel ctx empty (Const y [])
        v2 ← applyAll fuel ctx v1 vs
        done (Just v2)
    Nothing → done Nothing

accelerate : Fuel → Context → String → Primitive → Run Context
accelerate fuel ctx x p = do
    g ← globalNamed ctx x
    case g of λ where
      (Defined Nothing 0 a u v) → do
          (d , result) ← do
            v1 ← eval fuel ctx empty a
            accelerate-domains fuel ctx (arity p) v1 Nothing
          _ ← case result of λ where
            (VData y _ []) → require ((y == (Inductive.name d)) || accelerate-truthful p)
            _ → refused
          v2 ← eval fuel ctx empty (Const x [])
          let f = v2
          _ ← equations fuel ctx d (accelerate-addition fuel ctx (Inductive.name d)) p (applyAll fuel ctx f)
          done (withGlobal ctx x (Defined (Just p) 0 a u v))
      _ → refused

admit-refines : Declaration → Bool
admit-refines (Accelerated _ _) = True
admit-refines _ = False

admit-admitted : Fuel → Context → Declaration → Run Context
admit-admitted fuel c (Definition x count a u) = do
    let s = topScope (record c { universes = count })
    _ ← universeOf fuel s a
    _ ← do
      v1 ← eval fuel (Scope.ctx s) empty a
      check fuel s u v1
    done (withGlobal c x (Defined Nothing count a u (eval fuel c empty u)))
admit-admitted fuel c (Postulate x count a) = do
    _ ← universeOf fuel (topScope (record c { universes = count })) a
    done (withGlobal c x (Assumed count a))
admit-admitted fuel c (Accelerated y p) = accelerate fuel c y p
admit-admitted fuel c (Declared i) = do
    let s = topScope (record c { universes = Inductive.levels i })
    _ ← inScope s (Inductive.level i)
    _ ← checkParameters fuel s (Inductive.parameters i)
    v2 ← uniformParameters i
    let whole = record i { higher = list-any (λ k → not (list-null (Constructor.dimensions k))) (Inductive.constructors i) ; indices = (list-length (Inductive.parameters i) - v2) }
    checked ← checkConstructors fuel c whole (Inductive.constructors i) []
    done (withGlobal c (Inductive.name i) (Family checked))

admit : Fuel → Context → Declaration → Run Context
admit fuel ctx d = do
    let x = declarationName d
    _ ← require (not (map-member x (Context.globals ctx)) || admit-refines d)
    admit-admitted fuel ctx d
