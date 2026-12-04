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
