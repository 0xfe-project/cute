import Core.Rules
import Core.Meaning

namespace Core

open Term Place

variable {Q : Prop} {n m : Nat} {a b c d s t u v : Term}

theorem uni_means : Uni Q n a b ↔ Means Q (Uni Q) n a (El Q a) ∧ Means Q (Uni Q) n b (El Q b) ∧ El Q a = El Q b := by
  rw [uni_iff]
  constructor
  · rintro ⟨R, h, k⟩
    rw [h.el, k.el]
    exact ⟨h, k, rfl⟩
  · rintro ⟨h, k, e⟩
    exact ⟨_, h, e ▸ k⟩

theorem uni_mono (h : Uni Q n a b) (k : n ≤ m) : Uni Q m a b := by
  obtain ⟨R, h, h'⟩ := uni_iff.1 h
  exact uni_iff.2 ⟨R, h.mono k, h'.mono k⟩

theorem univ_means (h : n < m) : Means Q (Uni Q) m (univ n) (Uni Q n) := .univ .refl h

theorem el_univ : El Q (univ n) = Uni Q n := (univ_means (Nat.lt_succ_self n)).el

theorem isType_univ : IsType Q (univ n) := ⟨_, _, univ_means (Nat.lt_succ_self n)⟩

theorem el_nat : El Q nat = Numbers Q := (Means.nat (n := 0) .refl).el

theorem isType_nat : IsType Q nat := ⟨0, _, .nat .refl⟩

/-- `s` and `t` are equal elements of `a`, and `a` and `b` are types with the same elements. -/
structure Member (Q : Prop) (a b s t : Term) : Prop where
  type : IsType Q a
  type' : IsType Q b
  same : El Q a = El Q b
  el : El Q a s t

namespace Member

theorem symm (h : Member Q a b s t) : Member Q b a t s :=
  ⟨h.type', h.type, h.same.symm, h.same ▸ h.type.good.symm h.el⟩

theorem trans (h : Member Q a b s t) (k : Member Q b c t u) : Member Q a c s u :=
  ⟨h.type, k.type', h.same.trans k.same, h.type.good.trans h.el (h.same ▸ k.el)⟩

theorem head {s'} (e : step s = some s') (h : Member Q a b s' t) : Member Q a b s t :=
  ⟨h.type, h.type', h.same, h.type.good.head e h.el⟩

theorem uni (h : Member Q (univ n) (univ m) s t) : Uni Q n s t := el_univ (Q := Q) ▸ h.el

theorem of_uni (h : Uni Q n s t) : Member Q (univ n) (univ n) s t :=
  ⟨isType_univ, isType_univ, rfl, el_univ (Q := Q) ▸ h⟩

theorem retype (h : Uni Q n a b) (k : El Q a s t) : Member Q a b s t :=
  have ⟨x, y, e⟩ := uni_means.1 h
  ⟨⟨_, _, x⟩, ⟨_, _, y⟩, e, k⟩

end Member

/- Functions, pairs and paths -/

theorem pi_inv (h : IsType Q (pi a b)) : ∃ n, Means Q (Uni Q) n a (El Q a) ∧
    (∀ u, El Q a u u → Means Q (Uni Q) n (b.at u) (El Q (b.at u))) ∧
    El Q (pi a b) = Functions (El Q a) fun u => El Q (b.at u) := by
  obtain ⟨n, h⟩ := h.means
  obtain ⟨B, C, hb, hc, _, e⟩ := h.inside .refl rfl
  cases hb.el
  refine ⟨n, hb, fun u x => (hc u x).el ▸ hc u x, e.trans (Functions.congr fun u x => (hc u x).el.symm)⟩

theorem sigma_inv (h : IsType Q (sigma a b)) : ∃ n, Means Q (Uni Q) n a (El Q a) ∧
    (∀ u, El Q a u u → Means Q (Uni Q) n (b.at u) (El Q (b.at u))) ∧
    El Q (sigma a b) = Pairs (El Q a) fun u => El Q (b.at u) := by
  obtain ⟨n, h⟩ := h.means
  obtain ⟨B, C, hb, hc, _, e⟩ := h.inside .refl rfl
  cases hb.el
  refine ⟨n, hb, fun u x => (hc u x).el ▸ hc u x, e.trans (Pairs.congr fun u x => (hc u x).el.symm)⟩

theorem path_inv {e x y} (h : IsType Q (path e x y)) : ∃ n, (∀ r, Means Q (Uni Q) n (e.atPlace r) (El Q (e.atPlace r))) ∧
    (∀ r s, Agree r s → El Q (e.atPlace r) = El Q (e.atPlace s)) ∧
    El Q (e.atPlace start) x x ∧ El Q (e.atPlace finish) y y ∧
    El Q (path e x y) = Lines (fun r => El Q (e.atPlace r)) x y := by
  obtain ⟨n, h⟩ := h.means
  obtain ⟨E, he, c, hx, hy, e'⟩ := h.inside .refl rfl
  cases funext fun r => (he r).el
  exact ⟨n, he, c, hx, hy, e'⟩

theorem family_means (h : Uni Q n a b) (k : ∀ u v, El Q a u v → Uni Q n (c.at u) (d.at v)) :
    (∀ u, El Q a u u → Means Q (Uni Q) n (c.at u) (El Q (c.at u))) ∧
    (∀ u, El Q b u u → Means Q (Uni Q) n (d.at u) (El Q (c.at u))) ∧
    (∀ u v, El Q a u u → El Q a v v → El Q a u v → El Q (c.at u) = El Q (c.at v)) ∧
    El Q a = El Q b := by
  obtain ⟨x, y, e⟩ := uni_means.1 h
  refine ⟨fun u i => (uni_means.1 (k u u i)).1, fun u i => ?_, fun u v _ j i => ?_, e⟩
  · have := uni_means.1 (k u u (e ▸ i))
    exact this.2.2 ▸ this.2.1
  · exact (uni_means.1 (k u v i)).2.2.trans (uni_means.1 (k v v j)).2.2.symm

theorem pi_intro (h : Uni Q n a b) (k : ∀ u v, El Q a u v → Uni Q n (c.at u) (d.at v)) : Uni Q n (pi a c) (pi b d) := by
  obtain ⟨x, y, e⟩ := uni_means.1 h
  obtain ⟨i, j, l, _⟩ := family_means h k
  exact uni_iff.2 ⟨_, .pi .refl x i l, .pi .refl (e ▸ y) (fun u z => j u (e ▸ z)) l⟩

theorem sigma_intro (h : Uni Q n a b) (k : ∀ u v, El Q a u v → Uni Q n (c.at u) (d.at v)) :
    Uni Q n (sigma a c) (sigma b d) := by
  obtain ⟨x, y, e⟩ := uni_means.1 h
  obtain ⟨i, j, l, _⟩ := family_means h k
  exact uni_iff.2 ⟨_, .sigma .refl x i l, .sigma .refl (e ▸ y) (fun u z => j u (e ▸ z)) l⟩

theorem lines_ends {E : Place → Rel} (g : ∀ r, Good Q (E r)) {x x' y y'} (hx : E start x x') (hy : E finish y y') :
    Lines E x y = Lines E x' y' := by
  funext p q
  exact propext
    ⟨fun ⟨i, j, k⟩ => ⟨i, j, fun x1 x2 y1 y2 a b c d =>
      k x1 x2 y1 y2 ((g _).trans hx a) ((g _).trans hx b) ((g _).trans hy c) ((g _).trans hy d)⟩,
    fun ⟨i, j, k⟩ => ⟨i, j, fun x1 x2 y1 y2 a b c d =>
      k x1 x2 y1 y2 ((g _).trans ((g _).symm hx) a) ((g _).trans ((g _).symm hx) b)
        ((g _).trans ((g _).symm hy) c) ((g _).trans ((g _).symm hy) d)⟩⟩

theorem path_intro {e e' x x' y y'} (k : ∀ r s, Agree r s → Uni Q n (e.atPlace r) (e'.atPlace s))
    (hx : El Q (e.atPlace start) x x') (hy : El Q (e.atPlace finish) y y') : Uni Q n (path e x y) (path e' x' y') := by
  have m r := uni_means.1 (k r r .rfl)
  have g r : Good Q (El Q (e.atPlace r)) := (m r).1.good good_uni
  have l r s (a : Agree r s) : El Q (e.atPlace r) = El Q (e.atPlace s) :=
    (uni_means.1 (k r s a)).2.2.trans (m s).2.2.symm
  refine uni_iff.2 ⟨_, .path .refl (fun r => (m r).1) l ((g _).left hx) ((g _).left hy), ?_⟩
  rw [lines_ends g hx hy]
  exact .path .refl (fun r => (m r).2.2 ▸ (m r).2.1) l ((g _).right hx) ((g _).right hy)

theorem el_app {f g} (t : IsType Q (pi a b)) (h : El Q (pi a b) f g) (k : El Q a u v) : El Q (b.at u) (app f u) (app g v) := by
  obtain ⟨n, ha, _, e⟩ := pi_inv t
  rw [e] at h
  exact h.2.2 u v ((ha.good good_uni).left k) k

theorem el_first (h : IsType Q (sigma a b)) (k : El Q (sigma a b) s t) : El Q a (first s) (first t) := by
  obtain ⟨n, _, _, e⟩ := sigma_inv h
  rw [e] at k
  exact k.2.2.1

theorem el_second (h : IsType Q (sigma a b)) (k : El Q (sigma a b) s t) :
    El Q (b.at (first s)) (second s) (second t) := by
  obtain ⟨n, ha, _, e⟩ := sigma_inv h
  rw [e] at k
  exact k.2.2.2 ((ha.good good_uni).left k.2.2.1)

/- Recursion -/

theorem head_recur {R : Rel} (g : Good Q R) {c z f m n t} (r : Reaches m n) (h : R (recur c z f n) t) : R (recur c z f m) t := by
  induction r with
  | refl => exact h
  | head e _ ih => exact g.head (step_recur e) (ih h)

theorem el_recur {c z f c' z' f'} (hc : ∀ m n, Numbers Q m n → ∃ l, Uni Q l (c.at m) (c'.at n))
    (hz : El Q (c.at zero) z z')
    (hs : ∀ m n u v, Numbers Q m n → El Q (c.at m) u v → El Q (c.at (suc m)) (app (app f m) u) (app (app f' n) v))
    {m n} (h : Numbers Q m n) : El Q (c.at m) (recur c z f m) (recur c' z' f' n) := by
  have same {m n} (h : Numbers Q m n) : El Q (c.at m) = El Q (c.at n) := by
    obtain ⟨_, x⟩ := hc m n h
    obtain ⟨_, y⟩ := hc n n (Good.of_numbers.right h)
    exact (uni_means.1 x).2.2.trans (uni_means.1 y).2.2.symm
  have good {m n} (h : Numbers Q m n) : Good Q (El Q (c.at m)) := by
    obtain ⟨_, x⟩ := hc m n h
    exact (uni_means.1 x).1.good good_uni
  induction h with
  | @zero m n r r' =>
    have e : Numbers Q m zero := .zero r .refl
    refine head_recur (good e) r ((good e).symm (head_recur (good e) r' ((good e).symm ?_)))
    rw [same e]
    exact (good (.zero .refl .refl)).head_both rfl rfl hz
  | @suc m n m' n' r r' k ih =>
    have e : Numbers Q m (suc m') := .suc r .refl (Good.of_numbers.left k)
    refine head_recur (good e) r ((good e).symm (head_recur (good e) r' ((good e).symm ?_)))
    rw [same e]
    exact (good (.suc .refl .refl k)).head_both rfl rfl (hs _ _ _ _ k ih)
  | stuck k =>
    have g := good (.stuck k)
    obtain ⟨q, ⟨_, r, i⟩, ⟨_, r', i'⟩⟩ := k
    exact head_recur g r (g.symm (head_recur g r' (g.symm (g.stuck q i i'))))

/- Substitutions -/

abbrev Assignment := (Nat → Place) × (Nat → Term)

abbrev by' (W : Assignment) (t : Term) : Term := t.subst W.1 W.2

/-- `W` and `V` replace the variables of `g` by equal elements of their types. -/
structure Filled (Q : Prop) (g : Context) (W V : Assignment) : Prop where
  places : ∀ n, Agree (W.1 n) (V.1 n)
  terms : ∀ {n a}, Holds g n a → Member Q (by' W a) (by' V a) (W.2 n) (V.2 n)

namespace Filled

variable {g : Context} {W V : Assignment}

theorem symm (w : Filled Q g W V) : Filled Q g V W := ⟨fun n => (w.places n).symm, fun h => (w.terms h).symm⟩

theorem right (w : Filled Q g W V) : Filled Q g V V :=
  ⟨fun n => (w.places n).symm.trans (w.places n), fun h => (w.terms h).symm.trans (w.terms h)⟩

theorem left (w : Filled Q g W V) : Filled Q g W W := w.symm.right

theorem term (w : Filled Q g W V) (h : Member Q (by' W a) (by' V a) u v) :
    Filled Q (a :: g) (W.1, withTerm W.2 u) (V.1, withTerm V.2 v) where
  places := w.places
  terms h' := by
    cases h' with
    | newest => simpa [by', weaken_withTerm, withTerm] using h
    | older h' => simpa [by', weaken_withTerm, withTerm] using w.terms h'

theorem place (w : Filled Q g W V) {r s} (h : Agree r s) :
    Filled Q (lift g) (withPlace W.1 r, W.2) (withPlace V.1 s, V.2) where
  places n := by
    cases n with
    | zero => exact h
    | succ n => exact w.places n
  terms {n a} h' := by
    have : ∃ b, Holds g n b ∧ a = b.lifted := by
      clear w
      induction g generalizing n a with
      | nil => cases h'
      | cons b g ih =>
        cases h' with
        | newest => exact ⟨_, .newest, by simp [weaken, lifted, rename_rename, nextDim]⟩
        | older h' =>
          obtain ⟨c, i, rfl⟩ := ih h'
          exact ⟨_, .older i, by simp [weaken, lifted, rename_rename, nextDim]⟩
    obtain ⟨b, i, rfl⟩ := this
    simpa [by', lifted_withPlace] using w.terms i

end Filled

theorem el_lam {a' b' f f' : Term} (h : Uni Q n a c) (l : ∀ u v, El Q a u v → Uni Q n (b.at u) (b'.at v))
    (k : ∀ u v, El Q a u v → El Q (b.at u) (f.at u) (f'.at v)) : Member Q (pi a b) (pi c b') (lam a f) (lam a' f') := by
  have t := pi_intro h l
  refine .retype t ?_
  obtain ⟨_, _, _, e⟩ := pi_inv ⟨_, _, (uni_means.1 t).1⟩
  rw [e]
  exact ⟨⟨_, .refl, rfl⟩, ⟨_, .refl, rfl⟩, fun u v _ x =>
    ((uni_means.1 (l u v x)).1.good good_uni).head_both rfl rfl (k u v x)⟩

theorem el_pair {a' b' b'' u' v' : Term} (h : Uni Q n a c) (l : ∀ u v, El Q a u v → Uni Q n (b.at u) (b'.at v))
    (hu : El Q a u u') (hv : El Q (b.at u) v v') : Member Q (sigma a b) (sigma c b') (pair a b u v) (pair a' b'' u' v') := by
  have t := sigma_intro h l
  refine .retype t ?_
  have ga := (uni_means.1 h).1.good good_uni
  obtain ⟨_, _, _, e⟩ := sigma_inv ⟨_, _, (uni_means.1 t).1⟩
  rw [e]
  refine ⟨⟨_, .refl, rfl⟩, ⟨_, .refl, rfl⟩, ga.head_both rfl rfl hu, fun i => ?_⟩
  refine ((uni_means.1 (l _ _ i)).1.good good_uni).head_both rfl rfl ?_
  have j : El Q a (first (pair a b u v)) u := ga.head rfl (ga.left hu)
  rw [(family_means h l).2.2.1 _ _ i (ga.left hu) j]
  exact hv

theorem el_along {e e' t t' : Term} (l : ∀ r s, Agree r s → Uni Q n (e.atPlace r) (e'.atPlace s))
    (k : ∀ r s, Agree r s → El Q (e.atPlace r) (t.atPlace r) (t'.atPlace s)) :
    El Q (path e (t.atPlace start) (t.atPlace finish)) (along t) (along t') := by
  have m r := uni_means.1 (l r r .rfl)
  have g r : Good Q (El Q (e.atPlace r)) := (m r).1.good good_uni
  have t' := path_intro l ((g _).left (k start start .rfl)) ((g _).left (k finish finish .rfl))
  obtain ⟨_, _, c, _, _, e⟩ := path_inv ⟨_, _, (uni_means.1 t').1⟩
  rw [e]
  exact ⟨⟨_, .refl, rfl⟩, ⟨_, .refl, rfl⟩, fun x1 x2 y1 y2 a b c' d r s i =>
    by_place g c a b c' d i fun h h' => (g r).head_both (step_along h) (step_along h') (k r s i)⟩

theorem el_point {e x y p q x1 x2 y1 y2 : Term} (t : IsType Q (path e x y)) (h : El Q (path e x y) p q)
    (a : El Q (e.atPlace start) x x1) (b : El Q (e.atPlace start) x x2)
    (c : El Q (e.atPlace finish) y y1) (d : El Q (e.atPlace finish) y y2) {r s} (i : Agree r s) :
    El Q (e.atPlace r) (point x1 y1 p r) (point x2 y2 q s) := by
  obtain ⟨_, _, _, _, _, e'⟩ := path_inv t
  rw [e'] at h
  exact h.2.2 x1 x2 y1 y2 a b c d r s i

variable {g : Context}

/-- What a judgment says about all assignments that fill its context. -/
abbrev Holds' (Q : Prop) (g : Context) (s t a : Term) : Prop :=
  ∀ {W V : Assignment}, Filled Q g W V → Member Q (by' W a) (by' V a) (by' W s) (by' V t)

theorem Holds'.left (h : Holds' Q g s t a) : Holds' Q g s s a := fun w => (h w).trans (h w.right).symm

/-- Terms below a binder, for equal elements of the type of the variable. -/
theorem below_term {W V : Assignment} (w : Filled Q g W V) (h : Uni Q n (by' W a) (by' V a)) (k : Holds' Q (a :: g) s t b)
    {u v} (x : El Q (by' W a) u v) :
    Member Q ((b.subst W.1 (beneath W.2)).at u) ((b.subst V.1 (beneath V.2)).at v)
      ((s.subst W.1 (beneath W.2)).at u) ((t.subst V.1 (beneath V.2)).at v) := by
  simp only [at_withTerm]
  exact k (w.term (.retype h x))

theorem below_place {W V : Assignment} (w : Filled Q g W V) (k : Holds' Q (lift g) s t b) {r r'} (i : Agree r r') :
    Member Q ((b.subst (below W.1) (beside W.2)).atPlace r) ((b.subst (below V.1) (beside V.2)).atPlace r')
      ((s.subst (below W.1) (beside W.2)).atPlace r) ((t.subst (below V.1) (beside V.2)).atPlace r') := by
  simp only [at_withPlace]
  exact k (w.place i)

theorem by_at (W : Assignment) (t u : Term) : by' W (t.at u) = (t.subst W.1 (beneath W.2)).at (by' W u) := by
  simp only [by', subst_at, at_withTerm]

theorem by_atPlace (W : Assignment) (t : Term) (r : Place) :
    by' W (t.atPlace r) = (t.subst (below W.1) (beside W.2)).atPlace (r.placed W.1) := by
  simp only [by', subst_atPlace, at_withPlace]

theorem meant_recur {c z f c' z' f' : Term} {W V : Assignment} (w : Filled Q g W V) (hc : Holds' Q (nat :: g) c c' (univ n))
    (hz : Holds' Q g z z' (c.at zero)) (hf : Holds' Q g f f' (pi nat (pi c c.next))) :
    (∀ m n u v, Numbers Q m n → El Q ((c.subst W.1 (beneath W.2)).at m) u v →
      El Q ((c.subst W.1 (beneath W.2)).at (suc m)) (app (app (by' W f) m) u) (app (app (by' V f') n) v)) ∧
    ∀ {m n}, Numbers Q m n → El Q ((c.subst W.1 (beneath W.2)).at m)
      (recur (c.subst W.1 (beneath W.2)) (by' W z) (by' W f) m) (recur (c'.subst V.1 (beneath V.2)) (by' V z') (by' V f') n) := by
  have n0 : Uni Q 0 nat nat := uni_iff.2 ⟨_, .nat .refl, .nat .refl⟩
  have s : ∀ m n u v, Numbers Q m n → El Q ((c.subst W.1 (beneath W.2)).at m) u v →
      El Q ((c.subst W.1 (beneath W.2)).at (suc m)) (app (app (by' W f) m) u) (app (app (by' V f') n) v) := by
    intro m n u v i x
    have h := hf w
    have y := el_app h.type h.el (el_nat (Q := Q) ▸ i)
    obtain ⟨_, _, k, _⟩ := pi_inv h.type
    have := el_app ⟨_, _, k m (el_nat (Q := Q) ▸ Good.of_numbers.left i)⟩ y x
    rwa [next_subst, ← at_withTerm] at this
  refine ⟨s, fun i => el_recur (fun m n i => ⟨_, (below_term w n0 hc (el_nat (Q := Q) ▸ i)).uni⟩) ?_ s i⟩
  have := (hz w).el
  rwa [by_at] at this

/-- Every judgment that can be derived is true of the meanings. -/
theorem meant (d : Equal g s t a) : Holds' Q g s t a := by
  induction d with
  | symm _ ih => exact fun w => (ih w.symm).symm
  | trans _ _ ih ih' => exact fun w => (ih w).trans (ih' w.right)
  | conv _ _ ih ih' =>
    intro W V w
    have x := (ih' w.left).uni
    have e := (uni_means.1 x).2.2
    have h := ih w
    exact .retype (((ih' w.left).symm.trans (ih' w)).uni) (e ▸ h.el)
  | cumul _ l ih => exact fun w => .of_uni (uni_mono (ih w).uni l)
  | var h => exact fun w => w.terms h
  | univ l => exact fun w => .of_uni (uni_iff.2 ⟨_, univ_means l, univ_means l⟩)
  | nat => exact fun w => .of_uni (uni_iff.2 ⟨_, .nat .refl, .nat .refl⟩)
  | zero => exact fun w => ⟨isType_nat, isType_nat, rfl, el_nat (Q := Q) ▸ .zero .refl .refl⟩
  | suc _ ih => exact fun w => ⟨isType_nat, isType_nat, rfl, el_nat (Q := Q) ▸ .suc .refl .refl (el_nat (Q := Q) ▸ (ih w).el)⟩
  | recur _ _ _ _ hc hz hf hn =>
    intro W V w
    have n0 : Uni Q 0 nat nat := uni_iff.2 ⟨_, .nat .refl, .nat .refl⟩
    have h := (meant_recur w hc hz hf).2 (el_nat (Q := Q) ▸ (hn w).el)
    have t := below_term w n0 (Holds'.left hc) (Holds'.left hn w).el
    rw [by_at, by_at]
    exact .retype t.uni h
  | pi _ _ ih ih' => exact fun w => .of_uni (pi_intro (ih w).uni fun u v x =>
      (below_term w (Holds'.left ih w).uni ih' x).uni)
  | sigma _ _ ih ih' => exact fun w => .of_uni (sigma_intro (ih w).uni fun u v x =>
      (below_term w (Holds'.left ih w).uni ih' x).uni)
  | lam _ _ _ ih ih' ih'' =>
    intro W V w
    have h := (Holds'.left ih w).uni
    exact el_lam (uni_mono h (Nat.le_max_left _ _)) (fun u v x => uni_mono (below_term w h ih' x).uni (Nat.le_max_right _ _))
      fun u v x => (below_term w h ih'' x).el
  | app _ _ _ ih ih' ih'' =>
    intro W V w
    have h := ih' w
    have k := ih'' w
    rw [by_at, by_at]
    have k' := Holds'.left ih'' w
    have e := (ih (w.term k')).uni
    simp only [by', ← at_withTerm] at e
    exact .retype e (el_app h.type h.el k.el)
  | pair _ _ _ _ ih ih' hu hv =>
    intro W V w
    have h := (Holds'.left ih w).uni
    have k := (hv w).el
    rw [by_at] at k
    exact el_pair h (fun u v x => (below_term w h (Holds'.left ih') x).uni) (hu w).el k
  | first _ _ ih ih' => exact fun w => .retype (ih w).uni (el_first (ih' w).type (ih' w).el)
  | second _ _ _ ih ih' ih'' =>
    intro W V w
    have h := ih'' w
    rw [by_at, by_at]
    exact .retype (below_term w (ih w).uni ih' (el_first h.type (Holds'.left ih'' w).el)).uni (el_second h.type h.el)
  | path _ _ _ ih hx hy =>
    intro W V w
    have x := (hx w).el
    have y := (hy w).el
    rw [by_atPlace] at x y
    exact .of_uni (path_intro (fun r s i => (below_place w ih i).uni) x y)
  | @along g e t t' l _ _ ih ih' =>
    intro W V w
    have ht : Holds' Q (lift g) t t e := Holds'.left ih'
    have k := el_along (fun r s i => (below_place w ih i).uni) (fun r s i => (below_place w ih' i).el)
    have x := (below_place w ht (r := start) .rfl).el
    have y := (below_place w ht (r := finish) .rfl).el
    have p := path_intro (fun r s i => (below_place w ih i).uni) x y
    change Member Q (path _ (by' W (t.atPlace start)) (by' W (t.atPlace finish)))
      (path _ (by' V (t.atPlace start)) (by' V (t.atPlace finish))) _ _
    rw [by_atPlace, by_atPlace, by_atPlace, by_atPlace]
    exact .retype p k
  | @point g e x x' y y' p p' r r' l i _ _ _ _ ih hx hy hp =>
    intro W V w
    have a := (hx w).el
    have b := (hy w).el
    rw [by_atPlace] at a b
    have ga := (hx w).type.good
    have gb := (hy w).type.good
    rw [by_atPlace] at ga gb
    rw [by_atPlace, by_atPlace]
    exact .retype (below_place w ih (.placed w.places .rfl)).uni
      (el_point (hp w).type (hp w).el (ga.left a) a (gb.left b) b (.placed w.places i))
  | beta _ _ ih ih' =>
    intro W V w
    have h := ih (w.term (ih' w))
    simp only [by', subst_at]
    refine .head rfl ?_
    rw [at_withTerm]
    exact h
  | first_pair _ ih => exact fun w => .head rfl (ih w)
  | second_pair _ ih => exact fun w => .head rfl (ih w)
  | recur_zero _ ih => exact fun w => .head rfl (ih w)
  | recur_suc _ _ _ _ hc hz hf hn =>
    intro W V w
    have n0 : Uni Q 0 nat nat := uni_iff.2 ⟨_, .nat .refl, .nat .refl⟩
    have i : Numbers Q _ _ := el_nat (Q := Q) ▸ (hn w).el
    obtain ⟨s, r⟩ := meant_recur w hc hz hf
    rw [by_at, by_at]
    have j : El Q nat (suc _) (suc _) := (el_nat (Q := Q)).symm ▸ Numbers.suc .refl .refl i
    have u := (below_term w n0 hc j).uni
    exact .retype u (((uni_means.1 u).1.good good_uni).head rfl (s _ _ _ _ i (r i)))
  | @point_along g e t r _ ih =>
    intro W V w
    have a : Agree (r.placed W.1) (r.placed V.1) := .placed w.places .rfl
    have m := below_place w ih a
    rw [by_atPlace, by_atPlace, by_atPlace V t]
    cases k : (r.placed W.1).kind with
    | start =>
      have h := below_place w ih ((kind_start k).symm.trans a)
      have j := below_place w.left ih (kind_start k).symm
      refine ⟨m.type, m.type', m.same, m.type.good.head (step_start k) ?_⟩
      change El Q _ (by' W (t.atPlace start)) _
      rw [by_atPlace, ← j.same]
      exact h.el
    | finish =>
      have h := below_place w ih ((kind_finish k).symm.trans a)
      have j := below_place w.left ih (kind_finish k).symm
      refine ⟨m.type, m.type', m.same, m.type.good.head (step_finish k) ?_⟩
      change El Q _ (by' W (t.atPlace finish)) _
      rw [by_atPlace, ← j.same]
      exact h.el
    | between => exact .head (step_along k) m
  | point_start _ _ ih _ => exact fun w => .head rfl (ih w)
  | point_finish _ _ ih _ => exact fun w => .head rfl (ih w)
  | by_values _ _ _ _ ih hs ht hd =>
    intro W V w
    have h := hs w
    have k := ht w
    have h0 := (hs w.left).el
    refine ⟨h.type, h.type', h.same, ?_⟩
    obtain ⟨_, _, _, e⟩ := pi_inv h.type
    have k := k.type.good.right k.el
    rw [show El Q (by' W (pi _ _)) = _ from e] at h0 k ⊢
    refine ⟨h0.1, k.1, fun u v _ x => ?_⟩
    have := (below_term w (ih w).uni hd x).el
    rw [at_withTerm W.1, at_withTerm W.1, at_withTerm V.1] at this
    simp only [subst, weaken_withTerm, withTerm] at this
    rw [← at_withTerm] at this
    exact this
  | by_parts _ _ _ _ hs ht h1 h2 =>
    intro W V w
    have h := hs w
    have h0 := (hs w.left).el
    have k := (ht w).type.good.right (ht w).el
    have x := (h1 w).el
    have y := (h2 w).el
    refine ⟨h.type, h.type', h.same, ?_⟩
    obtain ⟨_, _, _, e⟩ := sigma_inv h.type
    rw [by_at] at y
    rw [show El Q (by' W (sigma _ _)) = _ from e] at h0 k ⊢
    exact ⟨h0.1, k.1, x, fun _ => y⟩
  | @by_points g e x y s t _ _ _ hs ht hd =>
    intro W V w
    have h := hs w
    have hw := (hs w.left).el
    have k := (ht w).el
    refine ⟨h.type, h.type', h.same, ?_⟩
    have good := h.type.good
    refine good.trans ?_ k
    have k' := good.left k
    obtain ⟨_, m, _, hx, hy, e'⟩ := path_inv h.type
    have g r := (m r).good good_uni
    have p r : El Q ((e.subst (below W.1) (beside W.2)).atPlace r)
        (point (by' W x) (by' W y) (by' W s) r) (point (by' W x) (by' W y) (by' W t) r) := by
      have := (below_place w.left hd (r := r) .rfl).el
      rw [at_withPlace, at_withPlace, at_withPlace] at this
      simp only [subst, lifted_withPlace, placed, withPlace] at this
      rw [← at_withPlace] at this
      exact this
    have t := h.type
    have i := good.settles hw
    have j := good.settles k'
    rw [show El Q (by' W (path _ _ _)) = _ from e']
    exact ⟨i, j, fun x1 x2 y1 y2 a b c d r s i =>
      (g r).trans (el_point t hw a hx c hy .rfl) ((g r).trans (p r) (el_point t k' hx b hy d i))⟩

end Core
