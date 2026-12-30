namespace Core

/-- A place on the interval. Variables are numbered from the nearest binder. -/
inductive Place where
  | dim (n : Nat)
  | start
  | finish
  | reverse (r : Place)
  | lower (r s : Place)
  | upper (r s : Place)

namespace Place

@[simp] def placed (q : Nat → Place) : Place → Place
  | dim n => q n
  | start => start
  | finish => finish
  | reverse r => reverse (r.placed q)
  | lower r s => lower (r.placed q) (s.placed q)
  | upper r s => upper (r.placed q) (s.placed q)

@[simp] theorem placed_placed (q p : Nat → Place) (r : Place) :
    (r.placed p).placed q = r.placed (fun n => (p n).placed q) := by
  induction r <;> simp_all

@[simp] theorem placed_dim (r : Place) : r.placed dim = r := by
  induction r <;> simp_all

/-- The four-element De Morgan algebra, which tells apart all places that differ. -/
abbrev Four := Bool × Bool

@[simp] def value (v : Nat → Four) : Place → Four
  | dim n => v n
  | start => (false, false)
  | finish => (true, true)
  | reverse r => (!(r.value v).2, !(r.value v).1)
  | lower r s => ((r.value v).1 && (s.value v).1, (r.value v).2 && (s.value v).2)
  | upper r s => ((r.value v).1 || (s.value v).1, (r.value v).2 || (s.value v).2)

theorem value_placed (v : Nat → Four) (q : Nat → Place) (r : Place) :
    (r.placed q).value v = r.value (fun n => (q n).value v) := by
  induction r <;> simp_all

end Place

open Place

def Agree (r s : Place) : Prop := ∀ v, r.value v = s.value v

theorem Agree.rfl {r : Place} : Agree r r := fun _ => Eq.refl _
theorem Agree.symm {r s : Place} (h : Agree r s) : Agree s r := fun v => (h v).symm
theorem Agree.trans {r s t : Place} (h : Agree r s) (k : Agree s t) : Agree r t := fun v => (h v).trans (k v)

theorem Agree.placed {q p : Nat → Place} (h : ∀ n, Agree (q n) (p n)) {r s : Place} (k : Agree r s) :
    Agree (r.placed q) (s.placed p) := by
  intro v
  rw [value_placed, value_placed, k, show (fun n => (q n).value v) = fun n => (p n).value v from funext fun n => h n v]

inductive Kind where
  | start
  | finish
  | between

def kindOf : Four → Kind
  | (false, false) => .start
  | (true, true) => .finish
  | _ => .between

def Place.kind (r : Place) : Kind := kindOf (r.value fun _ => (true, false))

theorem Agree.kind {r s : Place} (h : Agree r s) : r.kind = s.kind := by
  simp [Place.kind, h _]

theorem middle_says (r : Place) :
    (r.value (fun _ => (true, false)) = (false, false) → Agree r .start) ∧
    (r.value (fun _ => (true, false)) = (true, true) → Agree r .finish) ∧
    r.value (fun _ => (true, false)) ≠ (false, true) := by
  induction r with
  | dim n => simp
  | start => simp [Agree]
  | finish => simp [Agree]
  | reverse r ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    generalize hx : r.value (fun _ => (true, false)) = x at *
    obtain ⟨a, b⟩ := x
    cases a <;> cases b <;> simp_all [Agree]
  | lower r s ihr ihs | upper r s ihr ihs =>
    obtain ⟨h0, h1, h2⟩ := ihr
    obtain ⟨k0, k1, k2⟩ := ihs
    generalize hx : r.value (fun _ => (true, false)) = x at *
    generalize hy : s.value (fun _ => (true, false)) = y at *
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    cases a <;> cases b <;> cases c <;> cases d <;> simp_all [Agree]

theorem kind_start {r : Place} (h : r.kind = .start) : Agree r .start := by
  apply (middle_says r).1
  revert h
  unfold Place.kind
  generalize r.value (fun _ => (true, false)) = x
  obtain ⟨a, b⟩ := x
  cases a <;> cases b <;> simp [kindOf]

theorem kind_finish {r : Place} (h : r.kind = .finish) : Agree r .finish := by
  apply (middle_says r).2.1
  revert h
  unfold Place.kind
  generalize r.value (fun _ => (true, false)) = x
  obtain ⟨a, b⟩ := x
  cases a <;> cases b <;> simp [kindOf]

end Core
