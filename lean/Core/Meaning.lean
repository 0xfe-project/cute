import Core.Compute

namespace Core

open Term Place

abbrev Rel := Term → Term → Prop

def GetsStuck (t : Term) : Prop := ∃ s, Reaches t s ∧ IsStuck s

/-- `Q` says whether stuck terms count as elements. Any two of them then count as equal. -/
def Stuck (Q : Prop) : Rel := fun s t => Q ∧ GetsStuck s ∧ GetsStuck t

inductive Numbers (Q : Prop) : Rel
  | zero {s t} : Reaches s zero → Reaches t zero → Numbers Q s t
  | suc {s t m n} : Reaches s (suc m) → Reaches t (suc n) → Numbers Q m n → Numbers Q s t
  | stuck {s t} : Stuck Q s t → Numbers Q s t

def Functions (B : Rel) (C : Term → Rel) : Rel := fun f g =>
  Settles f ∧ Settles g ∧ ∀ u v, B u u → B u v → C u (app f u) (app g v)

def Pairs (B : Rel) (C : Term → Rel) : Rel := fun p q =>
  Settles p ∧ Settles q ∧ B (first p) (first q) ∧ (B (first p) (first p) → C (first p) (second p) (second q))

/-- The ends that `point` mentions may be any that are equal to `x` and `y`. -/
def Lines (E : Place → Rel) (x y : Term) : Rel := fun p q =>
  Settles p ∧ Settles q ∧ ∀ x1 x2 y1 y2, E start x x1 → E start x x2 → E finish y y1 → E finish y y2 →
    ∀ r s, Agree r s → E r (point x1 y1 p r) (point x2 y2 q s)

/-- `Means Q U n a R`: `a` is a type of the universe `n`, and `R` relates its equal elements.
`U` says the same about the universes below. -/
inductive Means (Q : Prop) (U : Nat → Rel) (n : Nat) : Term → Rel → Prop
  | stuck {a s} : Reaches a s → IsStuck s → Means Q U n a (Stuck Q)
  | nat {a} : Reaches a nat → Means Q U n a (Numbers Q)
  | univ {a m} : Reaches a (univ m) → m < n → Means Q U n a (U m)
  | pi {a b c B} {C : Term → Rel} : Reaches a (pi b c) → Means Q U n b B →
      (∀ u, B u u → Means Q U n (c.at u) (C u)) → (∀ u v, B u u → B v v → B u v → C u = C v) →
      Means Q U n a (Functions B C)
  | sigma {a b c B} {C : Term → Rel} : Reaches a (sigma b c) → Means Q U n b B →
      (∀ u, B u u → Means Q U n (c.at u) (C u)) → (∀ u v, B u u → B v v → B u v → C u = C v) →
      Means Q U n a (Pairs B C)
  | path {a e x y} {E : Place → Rel} : Reaches a (path e x y) → (∀ r, Means Q U n (e.atPlace r) (E r)) →
      (∀ r s, Agree r s → E r = E s) → E start x x → E finish y y → Means Q U n a (Lines E x y)

variable {Q : Prop} {U : Nat → Rel} {n m : Nat} {a b : Term} {R S : Rel}

theorem Means.mono (h : Means Q U n a R) (k : n ≤ m) : Means Q U m a R := by
  induction h with
  | stuck r i => exact .stuck r i
  | nat r => exact .nat r
  | univ r i => exact .univ r (Nat.lt_of_lt_of_le i k)
  | pi r _ _ c ihb ihc => exact .pi r ihb ihc c
  | sigma r _ _ c ihb ihc => exact .sigma r ihb ihc c
  | path r _ c hx hy ih => exact .path r ih c hx hy

theorem Means.congr {V : Nat → Rel} (h : Means Q U n a R) (k : ∀ i, i < n → U i = V i) : Means Q V n a R := by
  induction h with
  | stuck r i => exact .stuck r i
  | nat r => exact .nat r
  | univ r i => rw [k _ i]; exact .univ r i
  | pi r _ _ c ihb ihc => exact .pi r ihb ihc c
  | sigma r _ _ c ihb ihc => exact .sigma r ihb ihc c
  | path r _ c hx hy ih => exact .path r ih c hx hy

theorem Means.head (h : step a = some b) (k : Means Q U n b R) : Means Q U n a R := by
  cases k with
  | stuck r i => exact .stuck (.head h r) i
  | nat r => exact .nat (.head h r)
  | univ r i => exact .univ (.head h r) i
  | pi r hb hc c => exact .pi (.head h r) hb hc c
  | sigma r hb hc c => exact .sigma (.head h r) hb hc c
  | path r he c hx hy => exact .path (.head h r) he c hx hy

theorem Means.settles (h : Means Q U n a R) : Settles a := by
  cases h with
  | stuck r i => exact ⟨_, r, i.stops⟩
  | nat r | univ r _ | pi r _ _ _ | sigma r _ _ _ | path r _ _ _ _ => exact ⟨_, r, rfl⟩

/-- What the meaning of a type is made of, read off its outermost form. -/
def Inside (Q : Prop) (U : Nat → Rel) (n : Nat) (R : Rel) : Term → Prop
  | nat => R = Numbers Q
  | univ m => m < n ∧ R = U m
  | pi b c => ∃ (B : Rel) (C : Term → Rel), Means Q U n b B ∧ (∀ u, B u u → Means Q U n (c.at u) (C u)) ∧
      (∀ u v, B u u → B v v → B u v → C u = C v) ∧ R = Functions B C
  | sigma b c => ∃ (B : Rel) (C : Term → Rel), Means Q U n b B ∧ (∀ u, B u u → Means Q U n (c.at u) (C u)) ∧
      (∀ u v, B u u → B v v → B u v → C u = C v) ∧ R = Pairs B C
  | path e x y => ∃ E : Place → Rel, (∀ r, Means Q U n (e.atPlace r) (E r)) ∧ (∀ r s, Agree r s → E r = E s) ∧
      E start x x ∧ E finish y y ∧ R = Lines E x y
  | _ => R = Stuck Q

theorem Means.inside (h : Means Q U n a R) {t} (r : Reaches a t) (i : step t = none) : Inside Q U n R t := by
  cases h with
  | stuck r' k => cases r'.unique r k.stops i; cases t <;> simp_all [IsStuck, Inside]
  | nat r' => cases r'.unique r rfl i; rfl
  | univ r' k => cases r'.unique r rfl i; exact ⟨k, rfl⟩
  | pi r' hb hc c => cases r'.unique r rfl i; exact ⟨_, _, hb, hc, c, rfl⟩
  | sigma r' hb hc c => cases r'.unique r rfl i; exact ⟨_, _, hb, hc, c, rfl⟩
  | path r' he c hx hy => cases r'.unique r rfl i; exact ⟨_, he, c, hx, hy, rfl⟩

theorem Functions.congr {B : Rel} {C D : Term → Rel} (h : ∀ u, B u u → C u = D u) : Functions B C = Functions B D := by
  funext f g
  refine propext ⟨fun ⟨i, j, k⟩ => ⟨i, j, fun u v x y => ?_⟩, fun ⟨i, j, k⟩ => ⟨i, j, fun u v x y => ?_⟩⟩
  · rw [← h u x]; exact k u v x y
  · rw [h u x]; exact k u v x y

theorem Pairs.congr {B : Rel} {C D : Term → Rel} (h : ∀ u, B u u → C u = D u) : Pairs B C = Pairs B D := by
  funext p q
  refine propext ⟨fun ⟨i, j, x, k⟩ => ⟨i, j, x, fun y => ?_⟩, fun ⟨i, j, x, k⟩ => ⟨i, j, x, fun y => ?_⟩⟩
  · rw [← h _ y]; exact k y
  · rw [h _ y]; exact k y

/-- A type has only one meaning. -/
theorem Means.unique (h : Means Q U n a R) : ∀ {m S}, Means Q U m a S → R = S := by
  induction h with
  | stuck r i =>
    intro m S k
    have := k.inside r i.stops
    rename_i s
    cases s <;> simp_all [IsStuck, Inside]
  | nat r => intro m S k; exact (k.inside r rfl).symm
  | univ r i => intro m S k; exact (k.inside r rfl).2.symm
  | pi r _ _ _ ihb ihc =>
    intro m S k
    obtain ⟨B', C', hb, hc, _, rfl⟩ := k.inside r rfl
    cases ihb hb
    exact Functions.congr fun u x => ihc u x (hc u x)
  | sigma r _ _ _ ihb ihc =>
    intro m S k
    obtain ⟨B', C', hb, hc, _, rfl⟩ := k.inside r rfl
    cases ihb hb
    exact Pairs.congr fun u x => ihc u x (hc u x)
  | path r _ _ _ _ ih =>
    intro m S k
    obtain ⟨E', he, _, _, _, rfl⟩ := k.inside r rfl
    cases funext fun r => ih r (he r)
    rfl

/-- What the relations of all types have in common. -/
structure Good (Q : Prop) (R : Rel) : Prop where
  symm : ∀ {s t}, R s t → R t s
  trans : ∀ {s t u}, R s t → R t u → R s u
  head : ∀ {s s' t}, step s = some s' → R s' t → R s t
  stuck : ∀ {s t}, Q → IsStuck s → IsStuck t → R s t
  settles : ∀ {s t}, R s t → Settles s

namespace Good

theorem head_both (g : Good Q R) {s s' t t'} (h : step s = some s') (k : step t = some t') (r : R s' t') : R s t :=
  g.symm (g.head k (g.symm (g.head h r)))

theorem left (g : Good Q R) {s t} (r : R s t) : R s s := g.trans r (g.symm r)
theorem right (g : Good Q R) {s t} (r : R s t) : R t t := g.trans (g.symm r) r

theorem of_stuck : Good Q (Stuck Q) where
  symm h := ⟨h.1, h.2.2, h.2.1⟩
  trans h k := ⟨h.1, h.2.1, k.2.2⟩
  head h k := ⟨k.1, ⟨k.2.1.choose, .head h k.2.1.choose_spec.1, k.2.1.choose_spec.2⟩, k.2.2⟩
  stuck q h k := ⟨q, ⟨_, .refl, h⟩, ⟨_, .refl, k⟩⟩
  settles := fun ⟨_, ⟨s, r, k⟩, _⟩ => ⟨s, r, k.stops⟩

end Good

theorem Numbers.symm {s t} (h : Numbers Q s t) : Numbers Q t s := by
  induction h with
  | zero r r' => exact .zero r' r
  | suc r r' _ ih => exact .suc r' r ih
  | stuck h => exact .stuck (Good.of_stuck.symm h)

theorem Numbers.trans {s t} (h : Numbers Q s t) : ∀ {u}, Numbers Q t u → Numbers Q s u := by
  induction h with
  | zero r r' =>
    intro u k
    cases k with
    | zero q q' => exact .zero r q'
    | suc q _ _ => cases r'.unique q rfl rfl
    | stuck k => obtain ⟨_, ⟨s, q, i⟩, _⟩ := k; cases r'.unique q rfl i.stops; exact i.elim
  | suc r r' _ ih =>
    intro u k
    cases k with
    | zero q _ => cases r'.unique q rfl rfl
    | suc q q' k => cases r'.unique q rfl rfl; exact .suc r q' (ih k)
    | stuck k => obtain ⟨_, ⟨s, q, i⟩, _⟩ := k; cases r'.unique q rfl i.stops; exact i.elim
  | stuck h =>
    intro u k
    obtain ⟨o, hs, ⟨s, r', i⟩⟩ := h
    cases k with
    | zero q _ => cases r'.unique q i.stops rfl; exact i.elim
    | suc q _ _ => cases r'.unique q i.stops rfl; exact i.elim
    | stuck k => exact .stuck ⟨o, hs, k.2.2⟩

theorem Good.of_numbers : Good Q (Numbers Q) where
  symm := Numbers.symm
  trans h k := h.trans k
  head h k := by
    cases k with
    | zero r r' => exact .zero (.head h r) r'
    | suc r r' k => exact .suc (.head h r) r' k
    | stuck k => exact .stuck (Good.of_stuck.head h k)
  stuck q h k := .stuck (Good.of_stuck.stuck q h k)
  settles h := by
    cases h with
    | zero r _ => exact ⟨_, r, rfl⟩
    | suc r _ _ => exact ⟨_, r, rfl⟩
    | stuck k => exact Good.of_stuck.settles k

theorem Good.of_functions {B : Rel} {C : Term → Rel} (gb : Good Q B) (gc : ∀ u, B u u → Good Q (C u))
    (c : ∀ u v, B u u → B v v → B u v → C u = C v) : Good Q (Functions B C) where
  symm := fun ⟨i, j, k⟩ => ⟨j, i, fun u v x y => by
    have x' := gb.right y
    rw [c u v x x' y]
    exact (gc v x').symm (k v u x' (gb.symm y))⟩
  trans := fun ⟨i, _, k⟩ ⟨_, j, l⟩ => ⟨i, j, fun u v x y => (gc u x).trans (k u u x x) (l u v x y)⟩
  head h := fun ⟨i, j, k⟩ => ⟨i.head h, j, fun u v x y => (gc u x).head (step_app h) (k u v x y)⟩
  stuck q h k := ⟨⟨_, .refl, h.stops⟩, ⟨_, .refl, k.stops⟩, fun u _ x _ => (gc u x).stuck q h k⟩
  settles h := h.1

theorem Good.of_pairs {B : Rel} {C : Term → Rel} (gb : Good Q B) (gc : ∀ u, B u u → Good Q (C u))
    (c : ∀ u v, B u u → B v v → B u v → C u = C v) : Good Q (Pairs B C) where
  symm := fun ⟨i, j, x, k⟩ => ⟨j, i, gb.symm x, fun y => by
    have z := gb.left x
    rw [← c _ _ z y x]
    exact (gc _ z).symm (k z)⟩
  trans := fun ⟨i, _, x, k⟩ ⟨_, j, y, l⟩ => ⟨i, j, gb.trans x y, fun z => by
    have w := gb.left y
    refine (gc _ z).trans (k z) ?_
    rw [c _ _ z w x]
    exact l w⟩
  head h := fun ⟨i, j, x, k⟩ => ⟨i.head h, j, gb.head (step_first h) x, fun y => by
    have z := gb.left x
    refine (gc _ y).head (step_second h) ?_
    rw [c _ _ y z (gb.head (step_first h) z)]
    exact k z⟩
  stuck q h k := ⟨⟨_, .refl, h.stops⟩, ⟨_, .refl, k.stops⟩, gb.stuck q h k, fun y => (gc _ y).stuck q h k⟩
  settles h := h.1

/-- At an end of the interval, points of paths are equal if the ends are, and in between it is enough
to look at what the points compute to. -/
theorem by_place {E : Place → Rel} (g : ∀ r, Good Q (E r)) (c : ∀ r s, Agree r s → E r = E s)
    {x x1 x2 y y1 y2 p q} (hx1 : E start x x1) (hx2 : E start x x2) (hy1 : E finish y y1) (hy2 : E finish y y2)
    {r s} (e : Agree r s) (h : r.kind = .between → s.kind = .between → E r (point x1 y1 p r) (point x2 y2 q s)) :
    E r (point x1 y1 p r) (point x2 y2 q s) := by
  cases k : r.kind with
  | start =>
    refine (g r).head_both (step_start k) (step_start (e.kind ▸ k)) ?_
    rw [c r start (kind_start k)]
    exact (g start).trans ((g start).symm hx1) hx2
  | finish =>
    refine (g r).head_both (step_finish k) (step_finish (e.kind ▸ k)) ?_
    rw [c r finish (kind_finish k)]
    exact (g finish).trans ((g finish).symm hy1) hy2
  | between => exact h k (e.kind ▸ k)

theorem Good.of_lines {E : Place → Rel} (g : ∀ r, Good Q (E r)) (c : ∀ r s, Agree r s → E r = E s) {x y} :
    Good Q (Lines E x y) where
  symm := fun ⟨i, j, k⟩ => ⟨j, i, fun x1 x2 y1 y2 a b c' d r s e => by
    rw [c r s e]
    exact (g s).symm (k x2 x1 y2 y1 b a d c' s r e.symm)⟩
  trans := fun ⟨i, _, k⟩ ⟨_, j, l⟩ => ⟨i, j, fun x1 x2 y1 y2 a b c' d r s e =>
    (g r).trans (k x1 x1 y1 y1 a a c' c' r r .rfl) (l x1 x2 y1 y2 a b c' d r s e)⟩
  head h := fun ⟨i, j, k⟩ => ⟨i.head h, j, fun x1 x2 y1 y2 a b c' d r s e =>
    by_place g c a b c' d e fun m _ => (g r).head (step_point m h) (k x1 x2 y1 y2 a b c' d r s e)⟩
  stuck q h k := ⟨⟨_, .refl, h.stops⟩, ⟨_, .refl, k.stops⟩, fun x1 x2 y1 y2 a b c' d r s e =>
    by_place g c a b c' d e fun m m' => (g r).stuck q ⟨h, m⟩ ⟨k, m'⟩⟩
  settles h := h.1

theorem Means.good (gu : ∀ m, Good Q (U m)) (h : Means Q U n a R) : Good Q R := by
  induction h with
  | stuck _ _ => exact .of_stuck
  | nat _ => exact .of_numbers
  | univ _ _ => exact gu _
  | pi _ _ _ c ihb ihc => exact .of_functions ihb ihc c
  | sigma _ _ _ c ihb ihc => exact .of_pairs ihb ihc c
  | path _ _ c _ _ ih => exact .of_lines ih c

/-- `a` and `b` are equal types of the universe `n`: they have the same meaning. -/
def Uni (Q : Prop) (n : Nat) : Rel := fun a b =>
  ∃ R, Means Q (fun m => if _ : m < n then Uni Q m else fun _ _ => False) n a R ∧
    Means Q (fun m => if _ : m < n then Uni Q m else fun _ _ => False) n b R
termination_by n

theorem uni_iff : Uni Q n a b ↔ ∃ R, Means Q (Uni Q) n a R ∧ Means Q (Uni Q) n b R := by
  rw [Uni]
  constructor
  · intro ⟨R, h, k⟩
    exact ⟨R, h.congr (by intro i hi; simp [hi]), k.congr (by intro i hi; simp [hi])⟩
  · intro ⟨R, h, k⟩
    exact ⟨R, h.congr (by intro i hi; simp [hi]), k.congr (by intro i hi; simp [hi])⟩

theorem good_uni (n : Nat) : Good Q (Uni Q n) where
  symm h := by obtain ⟨R, h, k⟩ := uni_iff.1 h; exact uni_iff.2 ⟨R, k, h⟩
  trans h k := by
    obtain ⟨R, h, h'⟩ := uni_iff.1 h
    obtain ⟨S, k, k'⟩ := uni_iff.1 k
    cases h'.unique k
    exact uni_iff.2 ⟨R, h, k'⟩
  head h k := by obtain ⟨R, k, k'⟩ := uni_iff.1 k; exact uni_iff.2 ⟨R, k.head h, k'⟩
  stuck _ h k := uni_iff.2 ⟨_, .stuck .refl h, .stuck .refl k⟩
  settles h := by obtain ⟨R, h, _⟩ := uni_iff.1 h; exact h.settles

/-- `a` is a type of some universe. -/
def IsType (Q : Prop) (a : Term) : Prop := ∃ n R, Means Q (Uni Q) n a R

/-- Which terms are equal elements of `a`. -/
def El (Q : Prop) (a : Term) : Rel := fun s t => ∃ n R, Means Q (Uni Q) n a R ∧ R s t

theorem Means.el (h : Means Q (Uni Q) n a R) : El Q a = R := by
  funext s t
  exact propext ⟨fun ⟨_, _, k, r⟩ => h.unique k ▸ r, fun r => ⟨n, R, h, r⟩⟩

theorem IsType.means (h : IsType Q a) : ∃ n, Means Q (Uni Q) n a (El Q a) := by
  obtain ⟨n, R, h⟩ := h
  exact ⟨n, h.el ▸ h⟩

theorem IsType.good (h : IsType Q a) : Good Q (El Q a) := h.means.choose_spec.good good_uni

end Core
