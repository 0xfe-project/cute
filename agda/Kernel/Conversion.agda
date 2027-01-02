module Kernel.Conversion where

open import Equality using (_≡_; refl; cong)
open import Kernel.Heff
open import Kernel.Eval
open import Kernel.Interval
open import Kernel.Level
open import Kernel.Syntax
open import Kernel.Value

-- Translated from src/cute/kernel/conversion.hf by Kernel/translate.py. Do not edit it here.

folded : Fuel → Context → Value → Run Value
folded-resettled : Fuel → Context → Value → Run Value

folded none _ _ = stuck
folded (more fuel) ctx (VLazy l) = do
    v1 ← l
    folded fuel ctx v1
folded (more fuel) ctx v@(VNeutral n _) = if stale ctx n then (do
    v2 ← rebuilt fuel ctx [] n
    folded-resettled fuel ctx v2) else (done v)
folded (more fuel) ctx v = whnf fuel ctx v

folded-resettled none _ _ = stuck
folded-resettled (more fuel) c w@(VNeutral _ _) = done w
folded-resettled (more fuel) c w = folded fuel c w

unfolds : Context → Value → Bool
unfolds ctx (VNeutral _ (Unfolds h _)) = Context.visible ctx h
unfolds ctx (VNeutral _ (Calculates h _ _ _)) = Context.visible ctx h
unfolds _ _ = False

unfoldingsOf : Fuel → Context → Value → Run (List Neutral)
unfoldingsOf none _ _ = stuck
unfoldingsOf (more fuel) ctx v = do
    v1 ← folded fuel ctx v
    case v1 of λ where
      (VNeutral n (Unfolds h w)) → do
          v3 ← if Context.visible ctx h then (do
            v2 ← w
            unfoldingsOf fuel ctx v2) else (done [])
          done (n ∷ v3)
      (VNeutral n _) → done (n ∷ [])
      _ → done []

sameDefinition : Neutral → Neutral → Bool
sameDefinition (NConst x _) (NConst y _) = (x == y)
sameDefinition (NApp f _ _) (NApp g _ _) = sameDefinition f g
sameDefinition (NFst p) (NFst q) = sameDefinition p q
sameDefinition (NSnd p) (NSnd q) = sameDefinition p q
sameDefinition (NPApp p _ _ _) (NPApp q _ _ _) = sameDefinition p q
sameDefinition _ _ = False

sharedUse : Fuel → Context → Value → Value → Run (Maybe (Neutral × Neutral))
sharedUse fuel ctx v w = if ((Context.attempts ctx) == 0) then (done Nothing) else (do
    v1 ← unfoldingsOf fuel ctx w
    let others = v1
    v2 ← unfoldingsOf fuel ctx v
    done (list-head (list-concatMap (λ n → list-map (λ m → (n , m)) (list-keepIf (sameDefinition n) others)) v2)))

branchArguments-recursive : Argument → Bool
branchArguments-recursive a = ((Argument.shape a) /= NonRecursive)

branchArguments : Context → Eliminator → String → Run (Context × (List Value))
branchArguments ctx e x = do
    v1 ← constructorNamed ctx (Eliminator.family e) x
    let c = v1
    v2 ← argumentsFor ctx e x
    let arguments = v2
    let elements = (((list-length (Eliminator.motiveNames e) - 1) + list-length arguments) + list-length (list-keepIf branchArguments-recursive arguments))
    let total = (elements + list-length (Constructor.dimensions c))
    done (record ctx { level = (Context.level ctx + total) } , list-generate total (λ n → (if (n < elements) then VNeutral (NVar (Context.level ctx + n)) Rigid else VDim (dimension (Context.level ctx + n)))))

motiveArguments : Context → Eliminator → Context × (List Value)
motiveArguments ctx e = let
      count = list-length (Eliminator.motiveNames e)
    in (record ctx { level = (Context.level ctx + count) } , list-generate count (λ n → VNeutral (NVar (Context.level ctx + n)) Rigid))

sameSystem-meets : {a : Set} → Context → (Context → a → a → Run Bool) → (System a) → Face → a → Run Bool
sameSystem-meets ctx match ys f x = case restrictFace (Context.faces ctx) f of λ where
    Nothing → done True
    (Just g) → do
        let c = under ctx g
        if consistent g then (case active c ys of λ where
          (Total y) → match c x y
          (Partial _) → done False) else (done (list-any (λ (h , _) → maybe False (entails g) (restrictFace (Context.faces ctx) h)) ys))

sameSystem-covered : {a : Set} → Context → (Context → a → a → Run Bool) → (System a) → (System a) → Run Bool
sameSystem-covered ctx match xs ys = list-all! (λ (f , x) → sameSystem-meets ctx match ys f x) xs

sameSystem : {a : Set} → Context → (Context → a → a → Run Bool) → (System a) → (System a) → Run Bool
sameSystem ctx same bs cs = do
    v1 ← sameSystem-covered ctx same bs cs
    if v1 then (sameSystem-covered ctx (λ _ _ _ → done True) cs bs) else done False

sameDimensions : Context → (List Interval) → (List Interval) → Bool
sameDimensions ctx rs ss = list-all (λ (r , s) → sameInterval (restrict (Context.faces ctx) r) (restrict (Context.faces ctx) s)) (list-zip rs ss)

convert : Fuel → Context → Value → Value → Run Bool
compared : Fuel → Context → Value → Value → Run Bool
convertUnfolded : Fuel → Context → Value → Value → Run Bool
convertAll : Fuel → Context → (List Value) → (List Value) → Run Bool
convertClosure : Fuel → Context → Clo → Clo → Run Bool
convertLine : Fuel → Context → Line → Line → Run Bool
convertSystem : Fuel → Context → (System Line) → (System Line) → Run Bool
convertRigid : Fuel → Context → Value → Value → Run Bool
convertGlued : Fuel → Context → Value → Value → Value → Run Bool
convertNeutral : Fuel → Context → Neutral → Neutral → Run Bool
convertMotive : Fuel → Context → Eliminator → Eliminator → Run Bool
convertBranches : Fuel → Context → Eliminator → (List Branch) → (List Branch) → Run Bool

convert none _ _ _ = stuck
convert (more fuel) ctx v w = do
    v1 ← folded fuel ctx v
    v2 ← folded fuel ctx w
    compared fuel ctx v1 v2

compared none _ _ _ = stuck
compared (more fuel) ctx v@(VNeutral n _) w = case w of λ where
    (VNeutral m _) → if (unfolds ctx v || unfolds ctx w) then (do
        v1 ← convertNeutral fuel (record ctx { visible = (λ _ → False) }) n m
        if v1 then done True else (convertUnfolded fuel ctx v w)) else (convertNeutral fuel ctx n m)
    _ → do
        v2 ← whnf fuel ctx v
        convertRigid fuel ctx v2 w
compared (more fuel) ctx v w = do
    v3 ← whnf fuel ctx w
    convertRigid fuel ctx v v3

convertUnfolded none _ _ _ = stuck
convertUnfolded (more fuel) ctx v w = do
    v1 ← sharedUse fuel ctx v w
    case v1 of λ where
      (Just (n , m)) → do
          let after = record ctx { attempts = (Context.attempts ctx - 1) }
          v2 ← convertNeutral fuel after n m
          if v2 then done True else (do
            v3 ← whnf fuel ctx v
            v4 ← whnf fuel ctx w
            convertRigid fuel after v3 v4)
      Nothing → do
          v5 ← whnf fuel ctx v
          v6 ← whnf fuel ctx w
          convertRigid fuel ctx v5 v6

convertAll none _ _ _ = stuck
convertAll (more fuel) _ [] [] = done True
convertAll (more fuel) ctx (v ∷ vs) (w ∷ ws) = do
    v1 ← convert fuel ctx v w
    if v1 then (convertAll fuel ctx vs ws) else done False
convertAll (more fuel) _ _ _ = done False

convertClosure none _ _ _ = stuck
convertClosure (more fuel) ctx b c = do
    let inner = extend ctx
    v1 ← instantiate fuel b inner (fresh ctx)
    v2 ← instantiate fuel c inner (fresh ctx)
    convert fuel inner v1 v2

convertLine none _ _ _ = stuck
convertLine (more fuel) ctx b c = do
    let inner = extendDim ctx
    v1 ← at fuel b inner (freshDim ctx)
    v2 ← at fuel c inner (freshDim ctx)
    convert fuel inner v1 v2

convertSystem none _ _ _ = stuck
convertSystem (more fuel) ctx bs cs = sameSystem ctx (convertLine fuel) bs cs

convertRigid none _ _ _ = stuck
convertRigid (more fuel) ctx (VUniv l) (VUniv k) = sameLevel ctx l k
convertRigid (more fuel) ctx (VPi x a b) (VPi y c d) = do
    v1 ← convert fuel ctx a c
    if v1 then (convertClosure fuel ctx b d) else done False
convertRigid (more fuel) ctx (VSigma _ a b) (VSigma _ c d) = do
    v2 ← convert fuel ctx a c
    if v2 then (convertClosure fuel ctx b d) else done False
convertRigid (more fuel) ctx (VPathP _ a u v) (VPathP _ b w z) = do
    v3 ← convertLine fuel ctx a b
    if v3 then (do
      v4 ← convert fuel ctx u w
      if v4 then (convert fuel ctx v z) else done False) else done False
convertRigid (more fuel) ctx (VDim r) (VDim s) = done (sameInterval (restrict (Context.faces ctx) r) (restrict (Context.faces ctx) s))
convertRigid (more fuel) ctx (VLam _ b) (VLam _ c) = convertClosure fuel ctx b c
convertRigid (more fuel) ctx (VLam x b) w = convertClosure fuel ctx b (convertRigid-clo x w)
convertRigid (more fuel) ctx v (VLam x c) = convertClosure fuel ctx (convertRigid-clo2 v x) c
convertRigid (more fuel) ctx (VTuple a b) w = do
    v5 ← first fuel ctx w
    v6 ← convert fuel ctx a v5
    if v6 then (do
      v7 ← second fuel ctx w
      convert fuel ctx b v7) else done False
convertRigid (more fuel) ctx v (VTuple c d) = do
    v8 ← first fuel ctx v
    v9 ← convert fuel ctx v8 c
    if v9 then (do
      v10 ← second fuel ctx v
      convert fuel ctx v10 d) else done False
convertRigid (more fuel) ctx (VPLam _ b) w = convertLine fuel ctx b (lineBy ctx (λ c r → do
      v11 ← at fuel b c zero
      v12 ← at fuel b c one
      pathApply fuel c w v11 v12 r))
convertRigid (more fuel) ctx v (VPLam _ b) = convertLine fuel ctx (lineBy ctx (λ c r → do
      v13 ← at fuel b c zero
      v14 ← at fuel b c one
      pathApply fuel c v v13 v14 r)) b
convertRigid (more fuel) ctx (VGlue l a bs) (VGlue k b cs) = do
    v15 ← sameLevel ctx l k
    if v15 then (do
      v16 ← convert fuel ctx a b
      if v16 then (sameSystem ctx (convert fuel) bs cs) else done False) else done False
convertRigid (more fuel) ctx (VGlueElement t bs u) w = convertGlued fuel ctx t (VGlueElement t bs u) w
convertRigid (more fuel) ctx v (VGlueElement t cs w) = convertGlued fuel ctx t v (VGlueElement t cs w)
convertRigid (more fuel) ctx (VData x s ps) (VData y k qs) = if (x == y) then (do
    v17 ← sameLevels ctx s k
    if v17 then (convertAll fuel ctx ps qs) else done False) else done False
convertRigid (more fuel) _ (VNumeral _ m) (VNumeral _ n) = done (m == n)
convertRigid (more fuel) ctx (VNumeral d n) (VCon x s c ps vs rs) = do
    v18 ← expanded ctx (VNumeral d n)
    convertRigid fuel ctx v18 (VCon x s c ps vs rs)
convertRigid (more fuel) ctx (VCon x s c ps vs rs) (VNumeral d n) = do
    v19 ← expanded ctx (VNumeral d n)
    convertRigid fuel ctx (VCon x s c ps vs rs) v19
convertRigid (more fuel) ctx (VCon _ _ c _ vs rs) (VCon _ _ d _ ws ss) = if (c == d) then (do
    v20 ← convertAll fuel ctx vs ws
    if v20 then (done (sameDimensions ctx rs ss)) else done False) else done False
convertRigid (more fuel) ctx (VHComp _ bs u) (VHComp _ cs w) = do
    v21 ← convert fuel ctx u w
    if v21 then (convertSystem fuel ctx bs cs) else done False
convertRigid (more fuel) ctx (VNeutral n _) (VNeutral m _) = convertNeutral fuel ctx n m
convertRigid (more fuel) _ _ _ = done False

convertGlued none _ _ _ _ = stuck
convertGlued (more fuel) ctx t v w = do
    v1 ← glueForm fuel (record ctx { visible = (λ _ → True) }) t
    let glue = v1
    v2 ← unglue fuel ctx glue v
    v3 ← unglue fuel ctx glue w
    v4 ← convert fuel ctx v2 v3
    if v4 then (case glue of λ where
      (VGlue _ _ es) → case active ctx es of λ where
          (Partial fs) → list-all! (λ (f , _) → convert fuel (under ctx f) v w) (inhabited fs)
          (Total _) → convert fuel ctx v w
      _ → done False) else done False

convertNeutral none _ _ _ = stuck
convertNeutral (more fuel) _ (NVar i) (NVar j) = done (i == j)
convertNeutral (more fuel) ctx (NConst x s) (NConst y k) = if (x == y) then (sameLevels ctx s k) else done False
convertNeutral (more fuel) _ (NMeta m) (NMeta n) = done (m == n)
convertNeutral (more fuel) ctx (NApp n _ v) (NApp m _ w) = do
    v1 ← convertNeutral fuel ctx n m
    if v1 then (convert fuel ctx v w) else done False
convertNeutral (more fuel) ctx (NFst n) (NFst m) = convertNeutral fuel ctx n m
convertNeutral (more fuel) ctx (NSnd n) (NSnd m) = convertNeutral fuel ctx n m
convertNeutral (more fuel) ctx (NPApp n _ _ r) (NPApp m _ _ s) = if sameInterval (restrict (Context.faces ctx) r) (restrict (Context.faces ctx) s) then (convertNeutral fuel ctx n m) else done False
convertNeutral (more fuel) ctx (NTransp _ a r u) (NTransp _ b s w) = if sameInterval (restrict (Context.faces ctx) r) (restrict (Context.faces ctx) s) then (do
    v2 ← convertLine fuel ctx a b
    if v2 then (convert fuel ctx u w) else done False) else done False
convertNeutral (more fuel) ctx (NHComp a bs u) (NHComp b cs w) = do
    v3 ← convert fuel ctx a b
    if v3 then (do
      v4 ← convert fuel ctx u w
      if v4 then (convertSystem fuel ctx bs cs) else done False) else done False
convertNeutral (more fuel) ctx (NUnglue _ n) (NUnglue _ m) = convertNeutral fuel ctx n m
convertNeutral (more fuel) ctx (NElim e n) (NElim f m) = if ((Eliminator.family e) == (Eliminator.family f)) then (if ((list-length (Eliminator.motiveNames e)) == (list-length (Eliminator.motiveNames f))) then (do
    v5 ← convertNeutral fuel ctx n m
    if v5 then (do
      v6 ← convertMotive fuel ctx e f
      if v6 then (convertBranches fuel ctx e (Eliminator.branches e) (Eliminator.branches f)) else done False) else done False) else done False) else done False
convertNeutral (more fuel) _ _ _ = done False

convertMotive none _ _ _ = stuck
convertMotive (more fuel) ctx e f = do
    let (inner , vs) = motiveArguments ctx e
    v1 ← applyMulti fuel (Eliminator.motive e) [] inner vs
    v2 ← applyMulti fuel (Eliminator.motive f) [] inner vs
    convert fuel inner v1 v2

convertBranches none _ _ _ _ = stuck
convertBranches (more fuel) ctx e ((c , _ , b) ∷ bs) ((_ , _ , d) ∷ ds) = do
    v1 ← branchArguments ctx e c
    let (inner , vs) = v1
    v2 ← applyMulti fuel b [] inner vs
    v3 ← applyMulti fuel d [] inner vs
    v4 ← convert fuel inner v2 v3
    if v4 then (convertBranches fuel ctx e bs ds) else done False
convertBranches (more fuel) _ _ [] [] = done True
convertBranches (more fuel) _ _ _ _ = done False
