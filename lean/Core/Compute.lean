import Core.Term

namespace Core

open Term

/-- One step of the computation that finds the outermost form of a term. -/
def step : Term → Option Term
  | app (lam _ t) u => some (t.at u)
  | app f u => (step f).map (app · u)
  | first (pair _ _ u _) => some u
  | first p => (step p).map first
  | second (pair _ _ _ v) => some v
  | second p => (step p).map second
  | recur _ z _ zero => some z
  | recur c z f (suc n) => some (app (app f n) (recur c z f n))
  | recur c z f n => (step n).map (recur c z f)
  | point x y p r =>
    match r.kind, p with
    | .start, _ => some x
    | .finish, _ => some y
    | .between, along t => some (t.atPlace r)
    | .between, p => (step p).map (point x y · r)
  | _ => none

theorem step_app {f g u} (h : step f = some g) : step (app f u) = some (app g u) := by
  cases f <;> simp_all [step]

theorem step_first {f g} (h : step f = some g) : step (first f) = some (first g) := by
  cases f <;> simp_all [step]

theorem step_second {f g} (h : step f = some g) : step (second f) = some (second g) := by
  cases f <;> simp_all [step]

theorem step_recur {c z s f g} (h : step f = some g) : step (recur c z s f) = some (recur c z s g) := by
  cases f <;> simp_all [step]

theorem step_point {x y r f g} (k : r.kind = .between) (h : step f = some g) :
    step (point x y f r) = some (point x y g r) := by
  cases f <;> simp_all [step]

theorem step_start {x y p r} (k : Place.kind r = .start) : step (point x y p r) = some x := by
  simp [step, k]

theorem step_finish {x y p r} (k : Place.kind r = .finish) : step (point x y p r) = some y := by
  simp [step, k]

theorem step_along {x y t r} (k : Place.kind r = .between) : step (point x y (along t) r) = some (t.atPlace r) := by
  simp [step, k]

/-- A variable with arguments, projections and so on, which cannot compute. -/
def IsStuck : Term → Prop
  | var _ => True
  | app f _ => IsStuck f
  | first p => IsStuck p
  | second p => IsStuck p
  | recur _ _ _ n => IsStuck n
  | point _ _ p r => IsStuck p ∧ r.kind = .between
  | _ => False

theorem IsStuck.stops {t} (h : IsStuck t) : step t = none := by
  induction t with
  | app f u ih => cases f <;> simp_all [IsStuck, step]
  | first p ih => cases p <;> simp_all [IsStuck, step]
  | second p ih => cases p <;> simp_all [IsStuck, step]
  | recur c z f n _ _ _ ih => cases n <;> simp_all [IsStuck, step]
  | point x y p r _ _ ih => cases p <;> simp_all [IsStuck, step]
  | _ => simp_all [IsStuck, step]

inductive Reaches : Term → Term → Prop
  | refl {t} : Reaches t t
  | head {s t u} : step s = some t → Reaches t u → Reaches s u

theorem Reaches.unique {s a b} (h : Reaches s a) (k : Reaches s b) (ha : step a = none) (hb : step b = none) : a = b := by
  induction h with
  | refl => cases k with
    | refl => rfl
    | head h _ => simp_all
  | head h _ ih => cases k with
    | refl => simp_all
    | head h' k => rw [h] at h'; cases h'; exact ih k ha

/-- `t` can be computed until its outermost form is final. -/
def Settles (t : Term) : Prop := ∃ u, Reaches t u ∧ step u = none

theorem Settles.head {s t} (h : step s = some t) : Settles t → Settles s
  | ⟨u, r, n⟩ => ⟨u, .head h r, n⟩

end Core
