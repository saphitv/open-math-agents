import Mathlib

namespace ScalarLyapunov

open Filter Set
open scoped Topology

/-- A complete order-preserving scalar flow, with zero as an equilibrium. -/
structure ScalarFlow where
  run : ℝ → ℝ → ℝ
  start : ∀ x, run 0 x = x
  add : ∀ s t x, run (s+t) x = run s (run t x)
  fixed : ∀ t, run t 0 = 0
  ordered : ∀ t, StrictMono (run t)
  continuous : ∀ t, Continuous (run t)

variable (P : ScalarFlow)

def Stable := ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
  ∀ x : ℝ, |x| < δ → ∀ t : ℝ, 0 ≤ t → |P.run t x| < ε

def Attracts := ∀ x : ℝ, Tendsto (fun t => P.run t x) atTop (𝓝 0)

def StrictEnergy := ∀ x : ℝ, x ≠ 0 → StrictAnti (fun t => P.run t x ^ 2)

private theorem nonzero {x : ℝ} (hx : x ≠ 0) (t : ℝ) : P.run t x ≠ 0 := by
  rw [← P.fixed t]
  exact (P.ordered t).injective.ne hx

/-- An outward step repeats at every integer multiple of its duration. -/
private theorem step_towards (h : Attracts P) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (0 < x → P.run t x < x) ∧ (x < 0 → x < P.run t x) := by
  have lim : Tendsto (fun n : ℕ => P.run (t*(n:ℝ)) x) atTop (𝓝 0) :=
    (h x).comp (tendsto_natCast_atTop_atTop.const_mul_atTop ht)
  have step (n : ℕ) : P.run (t*((n+1:ℕ):ℝ)) x = P.run t (P.run (t*(n:ℝ)) x) := by
    rw [Nat.cast_succ, mul_add, mul_one, add_comm, P.add]
  constructor
  · intro hx
    by_contra! hn
    have bound (n : ℕ) : x ≤ P.run (t*(n:ℝ)) x := by
      induction n with
      | zero => simp [P.start]
      | succ n ih => rw [step]; exact hn.trans ((P.ordered t).monotone ih)
    exact hx.not_ge (le_of_tendsto_of_tendsto' tendsto_const_nhds lim bound)
  · intro hx
    by_contra! hn
    have bound (n : ℕ) : P.run (t*(n:ℝ)) x ≤ x := by
      induction n with
      | zero => simp [P.start]
      | succ n ih => rw [step]; exact ((P.ordered t).monotone ih).trans hn
    exact hx.not_ge (le_of_tendsto_of_tendsto' lim tendsto_const_nhds bound)

theorem energy_of_attracts (h : Attracts P) : StrictEnergy P := by
  intro x hx s t hst
  let y := P.run s x
  have hy : y ≠ 0 := nonzero P hx s
  have H := step_towards P h (sub_pos.mpr hst) y
  have E : P.run t x = P.run (t-s) y := by rw [← P.add, sub_add_cancel]
  change P.run t x ^ 2 < y ^ 2
  rw [E]
  rcases lt_or_gt_of_ne hy with hy | hy
  · have hneg := (P.ordered (t-s)) hy
    rw [P.fixed] at hneg
    exact (sq_lt_sq.mpr (by rw [abs_of_neg hneg, abs_of_neg hy]; linarith [H.2 hy]))
  · have hpos := (P.ordered (t-s)) hy
    rw [P.fixed] at hpos
    exact sq_lt_sq' (by linarith) (H.1 hy)

private theorem limit_zero (H : StrictEnergy P) {x l : ℝ}
    (h : Tendsto (fun t => P.run t x) atTop (𝓝 l)) : l = 0 := by
  have hshift : Tendsto (fun t : ℝ => P.run (t+1) x) atTop (𝓝 l) :=
    h.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
  have hsame : P.run 1 l = l := by
    apply tendsto_nhds_unique ((P.continuous 1).continuousAt.tendsto.comp h)
    simpa only [Function.comp_def, ← P.add, add_comm (1:ℝ)] using hshift
  by_contra hl
  have hh := H l hl (show (0:ℝ) < 1 by norm_num)
  simp only [hsame,P.start,lt_self_iff_false] at hh

theorem stable_and_attracts_of_energy (H : StrictEnergy P) : Stable P ∧ Attracts P := by
  constructor
  · refine fun ε hε => ⟨ε,hε,?_⟩
    intro x hx t ht
    by_cases hz : x = 0
    · simpa [hz,P.fixed] using hx
    have hh := (H x hz).antitone ht
    rw [P.start] at hh
    exact (sq_le_sq.mp hh).trans_lt hx
  · intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have neg (t : ℝ) : P.run t x < 0 := P.fixed t ▸ (P.ordered t) hx
      have mono : Monotone (fun t => P.run t x) := by
        intro s t hst
        have hle := sq_le_sq.mp ((H x hx.ne).antitone hst)
        rwa [abs_of_neg (neg t),abs_of_neg (neg s),neg_le_neg_iff] at hle
      have lim := tendsto_atTop_ciSup mono
        (show BddAbove (Set.range (fun t => P.run t x)) from ⟨0,by rintro _ ⟨t,rfl⟩; exact (neg t).le⟩)
      rwa [limit_zero P H lim] at lim
    · simpa only [P.fixed] using (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℝ)))
    · have pos (t : ℝ) : 0 < P.run t x := P.fixed t ▸ (P.ordered t) hx
      have anti : Antitone (fun t => P.run t x) := by
        intro s t hst
        have hle := sq_le_sq.mp ((H x hx.ne').antitone hst)
        rwa [abs_of_pos (pos t),abs_of_pos (pos s)] at hle
      have lim := tendsto_atTop_ciInf anti
        (show BddBelow (Set.range (fun t => P.run t x)) from ⟨0,by rintro _ ⟨t,rfl⟩; exact (pos t).le⟩)
      rwa [limit_zero P H lim] at lim

/-- For a complete scalar ODE with unique trajectories, rest points give stationary orbits. -/
theorem scalar_quadratic_converse (f : ℝ → ℝ)
    (ode : ∀ x t, HasDerivAt (fun s => P.run s x) (f (P.run t x)) t)
    (rest : ∀ x, f x = 0 → ∀ t, P.run t x = x) :
    ((Stable P ∧ Attracts P) ↔ StrictEnergy P) ∧
    (StrictEnergy P ↔ ∀ x : ℝ, x ≠ 0 → x * f x < 0) := by
  have d (x t : ℝ) : HasDerivAt (fun s => P.run s x ^ 2) (2 * (P.run t x * f (P.run t x))) t := by
    have hh := (ode x t).fun_pow 2
    simpa! only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_assoc] using hh
  refine ⟨⟨fun h => energy_of_attracts P h.2, stable_and_attracts_of_energy P⟩,⟨?_,?_⟩⟩
  · intro H x hx
    have le := (H x hx).antitone.deriv_nonpos (x := 0)
    rw [(d x 0).deriv, P.start] at le
    have fn : f x ≠ 0 := by
      intro hz
      have hh := H x hx (show (0:ℝ) < 1 by norm_num)
      simp only [rest x hz,lt_self_iff_false] at hh
    exact lt_of_le_of_ne (by linarith) (mul_ne_zero hx fn)
  · intro h x hx
    apply strictAnti_of_deriv_neg
    intro t
    rw [(d x t).deriv]
    exact mul_neg_of_pos_of_neg (by norm_num) (h _ (nonzero P hx t))

end ScalarLyapunov
#print axioms ScalarLyapunov.scalar_quadratic_converse

namespace ScalarLyapunov

open Filter Set
open scoped Topology

variable (P : ScalarFlow)

/-- Velocity cannot change sign on a nonstationary autonomous scalar orbit. -/
theorem scalar_direction (f : ℝ → ℝ) (hf : Continuous f)
    (ode : ∀ x t, HasDerivAt (fun s => P.run s x) (f (P.run t x)) t)
    (rest : ∀ x, f x = 0 → ∀ t, P.run t x = x) (x : ℝ) :
    (0 < f x → StrictMono (fun t => P.run t x)) ∧
    (f x < 0 → StrictAnti (fun t => P.run t x)) := by
  let v := fun t => f (P.run t x)
  have vc : Continuous v := hf.comp (continuous_iff_continuousAt.mpr fun t => (ode x t).continuousAt)
  have start : v 0 = f x := by simp [v, P.start]
  have vanishes {s : ℝ} (h : v s = 0) : f x = 0 := by
    have eq := rest (P.run s x) h (-s)
    rw [← P.add, neg_add_cancel, P.start] at eq
    exact (congrArg f eq).trans h
  constructor
  · intro hx
    apply strictMono_of_deriv_pos
    intro t
    rw [(ode x t).deriv]
    by_contra! h
    obtain ⟨s, hs⟩ := intermediate_value_univ t 0 vc (show 0 ∈ Icc (v t) (v 0) from ⟨h, start.symm ▸ hx.le⟩)
    exact hx.ne' (vanishes hs)
  · intro hx
    apply strictAnti_of_deriv_neg
    intro t
    rw [(ode x t).deriv]
    by_contra! h
    obtain ⟨s, hs⟩ := intermediate_value_univ 0 t vc (show 0 ∈ Icc (v 0) (v t) from ⟨start.symm ▸ hx.le, h⟩)
    exact hx.ne (vanishes hs)

open scoped NNReal

/-- Stability is equivalent to arbitrarily small intervals with inward or stationary endpoints. -/
theorem stable_iff_barriers (f : ℝ → ℝ) (hf : Continuous f)
    (ode : ∀ x t, HasDerivAt (fun s => P.run s x) (f (P.run t x)) t)
    (rest : ∀ x, f x = 0 → ∀ t, P.run t x = x) :
    Stable P ↔ ∀ ε : ℝ, 0 < ε → ∃ a b : ℝ,
      -ε < a ∧ a < 0 ∧ 0 < b ∧ b < ε ∧ 0 ≤ f a ∧ f b ≤ 0 := by
  have dir := scalar_direction P f hf ode rest
  constructor
  · intro h ε he
    obtain ⟨δ,hd,hs⟩ := h (ε/2) (half_pos he)
    let lo : ℝ≥0 → ℝ := fun t => P.run t (-(δ/2))
    let hi : ℝ≥0 → ℝ := fun t => P.run t (δ/2)
    have hl (t : ℝ≥0) : -(ε/2) ≤ lo t := (abs_lt.mp
      (hs _ (by rw [abs_neg,abs_of_pos (half_pos hd)]; linarith) _ t.property)).1.le
    have hh (t : ℝ≥0) : hi t ≤ ε/2 := (abs_lt.mp
      (hs _ (by rw [abs_of_pos (half_pos hd)]; linarith) _ t.property)).2.le
    have L : BddBelow (range lo) := ⟨_,by rintro _ ⟨t,rfl⟩; exact hl t⟩
    have U : BddAbove (range hi) := ⟨_,by rintro _ ⟨t,rfl⟩; exact hh t⟩
    refine ⟨⨅ t, lo t, ⨆ t, hi t, (by linarith : -ε < -(ε/2)).trans_le (le_ciInf hl),
      (ciInf_le L (0 : ℝ≥0)).trans_lt ?_, lt_of_lt_of_le ?_ (le_ciSup U (0 : ℝ≥0)),
      (ciSup_le hh).trans_lt (by linarith), ?_, ?_⟩
    · simpa [lo,P.start] using neg_lt_zero.mpr (half_pos hd)
    · simpa [hi,P.start] using half_pos hd
    · by_contra! hneg
      have bad := (dir _).2 hneg (show (0:ℝ) < 1 by norm_num)
      change P.run 1 (⨅ t, lo t) < P.run 0 (⨅ t, lo t) at bad
      rw [P.start, Monotone.map_ciInf_of_continuousAt (P.continuous 1).continuousAt
        (P.ordered 1).monotone L] at bad
      apply bad.not_ge
      apply le_ciInf
      intro t
      simpa [lo, P.add] using ciInf_le L ((1 : ℝ≥0) + t)
    · by_contra! hpos
      have bad := (dir _).1 hpos (show (0:ℝ) < 1 by norm_num)
      change P.run 0 (⨆ t, hi t) < P.run 1 (⨆ t, hi t) at bad
      rw [P.start, Monotone.map_ciSup_of_continuousAt (P.continuous 1).continuousAt
        (P.ordered 1).monotone U] at bad
      apply bad.not_ge
      apply ciSup_le
      intro t
      simpa [hi, P.add] using le_ciSup U ((1 : ℝ≥0) + t)
  · intro h ε he
    obtain ⟨a,b,ha,han,hbp,hb,fa,fb⟩ := h ε he
    refine ⟨min (-a) b,lt_min (neg_pos.mpr han) hbp,?_⟩
    intro x hx t ht
    have xa := (abs_lt.mp (lt_of_lt_of_le hx (min_le_left _ _))).1
    have xb := (abs_lt.mp (lt_of_lt_of_le hx (min_le_right _ _))).2
    have al : a ≤ P.run t a := by
      rcases fa.lt_or_eq with hp | hz
      · simpa only [P.start] using ((dir a).1 hp).monotone ht
      · rw [rest a hz.symm t]
    have bu : P.run t b ≤ b := by
      rcases fb.lt_or_eq with hn | hz
      · simpa only [P.start] using ((dir b).2 hn).antitone ht
      · rw [rest b hz t]
    exact abs_lt.mpr ⟨ha.trans_le (al.trans ((P.ordered t).monotone (by linarith))),
      (lt_of_lt_of_le ((P.ordered t) xb) bu).trans hb⟩

/-- A whole open interval of initial states converges to the origin. -/
def LocallyAttracts := ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, |x| < r →
  Tendsto (fun t => P.run t x) atTop (𝓝 0)

/-- A finite limit of a complete scalar flow is fixed by each time map. -/
private theorem limit_fixed {x l : ℝ}
    (h : Tendsto (fun t => P.run t x) atTop (𝓝 l)) (s : ℝ) : P.run s l = l := by
  have hshift : Tendsto (fun t : ℝ => P.run (t+s) x) atTop (𝓝 l) :=
    h.comp (tendsto_atTop_add_const_right atTop s tendsto_id)
  apply tendsto_nhds_unique ((P.continuous s).continuousAt.tendsto.comp h)
  simpa only [Function.comp_def, ← P.add, add_comm s] using hshift

/-- Local asymptotic stability is equivalent to strict inward velocity on some
punctured neighborhood, for a scalar flow with the phase-line direction property. -/
theorem scalar_local_converse_of_direction (f : ℝ → ℝ)
    (direction : ∀ x : ℝ, (0 < f x → StrictMono (fun t => P.run t x)) ∧
      (f x < 0 → StrictAnti (fun t => P.run t x)))
    (rest : ∀ x, f x = 0 → ∀ t, P.run t x = x) :
    (Stable P ∧ LocallyAttracts P) ↔
      ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, |x| < r → x ≠ 0 → x * f x < 0 := by
  constructor
  · rintro ⟨_,r,hr,attract⟩
    refine ⟨r,hr,?_⟩
    intro x hx hn
    have lim := attract x hx
    have noRest : f x ≠ 0 := by
      intro hz
      simp only [rest x hz] at lim
      exact hn (tendsto_nhds_unique tendsto_const_nhds lim)
    rcases lt_or_gt_of_ne hn with xn | xp
    · apply mul_neg_of_neg_of_pos xn
      apply lt_of_not_ge
      intro h
      have anti := ((direction x).2 (lt_of_le_of_ne h noRest)).antitone
      have bound : ∀ᶠ t : ℝ in atTop, P.run t x ≤ x := by
        filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
        simpa only [P.start] using anti ht
      exact xn.not_ge (le_of_tendsto lim bound)
    · apply mul_neg_of_pos_of_neg xp
      apply lt_of_not_ge
      intro h
      have mono := ((direction x).1 (lt_of_le_of_ne h noRest.symm)).monotone
      have bound : ∀ᶠ t : ℝ in atTop, x ≤ P.run t x := by
        filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
        simpa only [P.start] using mono ht
      exact xp.not_ge (ge_of_tendsto lim bound)
  · rintro ⟨r,hr,sign⟩
    have orbit (x : ℝ) (hx : |x| < r) :
        (∀ t : ℝ, 0 ≤ t → |P.run t x| ≤ |x|) ∧
        ∃ l : ℝ, Tendsto (fun t => P.run t x) atTop (𝓝 l) := by
      rcases lt_trichotomy x 0 with xn | rfl | xp
      · have mono := ((direction x).1 (by nlinarith [sign x hx xn.ne])).monotone
        have neg (t : ℝ) : P.run t x < 0 := P.fixed t ▸ (P.ordered t) xn
        constructor
        · intro t ht
          rw [abs_of_neg (neg t), abs_of_neg xn, neg_le_neg_iff]
          simpa only [P.start] using mono ht
        · exact ⟨_,tendsto_atTop_ciSup mono ⟨0,by rintro _ ⟨t,rfl⟩; exact (neg t).le⟩⟩
      · simp only [P.fixed,abs_zero,le_refl,implies_true,true_and]
        exact ⟨0,tendsto_const_nhds⟩
      · have anti := ((direction x).2 (by nlinarith [sign x hx xp.ne'])).antitone
        have pos (t : ℝ) : 0 < P.run t x := P.fixed t ▸ (P.ordered t) xp
        constructor
        · intro t ht
          rw [abs_of_pos (pos t), abs_of_pos xp]
          simpa only [P.start] using anti ht
        · exact ⟨_,tendsto_atTop_ciInf anti ⟨0,by rintro _ ⟨t,rfl⟩; exact (pos t).le⟩⟩
    constructor
    · intro ε hε
      refine ⟨min r ε,lt_min hr hε,?_⟩
      intro x hx t ht
      exact ((orbit x (lt_min_iff.mp hx).1).1 t ht).trans_lt (lt_min_iff.mp hx).2
    · refine ⟨r,hr,?_⟩
      intro x hx
      obtain ⟨bound,l,lim⟩ := orbit x hx
      have hl : |l| < r := (le_of_tendsto lim.abs (by
        filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
        exact bound t ht)).trans_lt hx
      have zero : l = 0 := by
        by_contra hn
        have h := sign l hl hn
        rcases lt_trichotomy (f l) 0 with hneg | heq | hpos
        · have contra := (direction l).2 hneg (show (0:ℝ)<1 by norm_num)
          simp only [limit_fixed P lim, lt_self_iff_false] at contra
        · simp [heq] at h
        · have contra := (direction l).1 hpos (show (0:ℝ)<1 by norm_num)
          simp only [limit_fixed P lim, lt_self_iff_false] at contra
      rwa [zero] at lim

end ScalarLyapunov
#print axioms ScalarLyapunov.scalar_local_converse_of_direction

namespace ScalarLyapunov
open Filter Set
open scoped Topology

/-- Every locally asymptotically stable complete scalar ODE admits the same
classical Lyapunov function x², strictly decreasing along each nearby nonzero orbit. -/
theorem scalar_local_quadratic_converse (P : ScalarFlow) (f : ℝ → ℝ) (hf : Continuous f)
    (ode : ∀ x t, HasDerivAt (fun s => P.run s x) (f (P.run t x)) t)
    (rest : ∀ x, f x = 0 → ∀ t, P.run t x = x) :
    ((Stable P ∧ LocallyAttracts P) ↔
      ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, |x| < r → x ≠ 0 → x * f x < 0) ∧
    ((Stable P ∧ LocallyAttracts P) ↔
      ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, |x| < r → x ≠ 0 →
        StrictAnti (fun t => P.run t x ^ 2)) := by
  have direction := scalar_direction P f hf ode rest
  have sign := scalar_local_converse_of_direction P f direction rest
  refine ⟨sign,sign.trans ⟨?_,?_⟩⟩
  · rintro ⟨r,hr,h⟩
    refine ⟨r,hr,?_⟩
    intro x hx hn s t hst
    apply sq_lt_sq.mpr
    rcases lt_or_gt_of_ne hn with xn | xp
    · have mono := (direction x).1 (by nlinarith [h x hx hn])
      have neg (u : ℝ) : P.run u x < 0 := P.fixed u ▸ (P.ordered u) xn
      rw [abs_of_neg (neg t),abs_of_neg (neg s),neg_lt_neg_iff]
      exact mono hst
    · have anti := (direction x).2 (by nlinarith [h x hx hn])
      have pos (u : ℝ) : 0 < P.run u x := P.fixed u ▸ (P.ordered u) xp
      rw [abs_of_pos (pos t),abs_of_pos (pos s)]
      exact anti hst
  · rintro ⟨r,hr,h⟩
    refine ⟨r,hr,?_⟩
    intro x hx hn
    have energy := h x hx hn
    have hd : HasDerivAt (fun t => P.run t x ^ 2) (2 * (x * f x)) 0 := by
      simpa! only [Nat.cast_ofNat,Nat.add_one_sub_one,pow_one,mul_assoc,P.start] using
        (ode x 0).fun_pow 2
    have le := energy.antitone.deriv_nonpos (x := 0)
    rw [hd.deriv] at le
    have fn : f x ≠ 0 := by
      intro hz
      have hh := energy (show (0:ℝ) < 1 by norm_num)
      simp only [rest x hz,lt_self_iff_false] at hh
    exact lt_of_le_of_ne (by linarith) (mul_ne_zero hn fn)

end ScalarLyapunov

#print axioms ScalarLyapunov.stable_iff_barriers
#print axioms ScalarLyapunov.scalar_local_quadratic_converse
