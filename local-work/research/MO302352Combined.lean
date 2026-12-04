import Mathlib
namespace OMA.S_mo_302352
open Polynomial

/-- Upper half of the coefficient vector, in descending degree order. -/
noncomputable def coeffVector (n : ℕ) (u : Fin n → ℝ) (j : Fin n) : ℝ :=
  (∏ i, (X^2 - C (u i) * X + 1 : ℝ[X])).coeff (2 * n - (j.val + 1))

/-- The coefficient region Vₙ of DiPippo and Howe, §2.1. Pairing each unit root
with its conjugate gives a factor X² − u X + 1 with −2 ≤ u ≤ 2. -/
def body (n : ℕ) : Set (Fin n → ℝ) :=
  coeffVector n '' {u | ∀ i, u i ∈ Set.Icc (-2 : ℝ) 2}

def gridPoints {n : ℕ} (S : Set (Fin n → ℝ)) (a h : Fin n → ℝ) : Set (Fin n → ℤ) :=
  {z | (fun i => a i + (z i : ℝ) * h i) ∈ S}

/-- The largest coordinate spacing of an axis-parallel rectangular grid. -/
noncomputable def mesh {m : ℕ} (h : Fin (m + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty h

/-- Error in the volume-normalized count, divided by the actual mesh. -/
noncomputable def discrepancy {m : ℕ} (S : Set (Fin (m + 1) → ℝ))
    (a h : Fin (m + 1) → ℝ) : ℝ :=
  |((gridPoints S a h).ncard : ℝ) * (∏ i, h i) - (MeasureTheory.volume S).toReal| / mesh h

def errors {m : ℕ} (S : Set (Fin (m + 1) → ℝ)) (D : ℝ) : Set ℝ :=
  insert 0 {e | ∃ a h, (∀ i, 0 < h i) ∧ mesh h ≤ D ∧ e = discrepancy S a h}

/-- The least nonnegative constant in the quoted lattice estimate with mesh at most D. -/
noncomputable def best {m : ℕ} (S : Set (Fin (m + 1) → ℝ)) (D : ℝ) : ℝ :=
  sSup (errors S D)
open Polynomial Filter Topology

theorem body_nonempty (n : ℕ) : (body n).Nonempty :=
  ⟨_, (fun _ => 0), fun _ => by norm_num, rfl⟩

private theorem coeff_quad (p : ℝ[X]) (t : ℝ) (k : ℕ) :
    (p * (X^2 - C t * X + 1)).coeff k =
    (if 2 ≤ k then p.coeff (k-2) else 0) -
     t * (if 1 ≤ k then p.coeff (k-1) else 0) + p.coeff k := by
  rw [show p * (X ^ 2 - C t * X + 1) =
    p * X ^ 2 - C t * (p * X ^ 1) + p by ring]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_mul_X_pow']

private theorem coeff_prod_bound {n : ℕ} (u : Fin n → ℝ) (hu : ∀ i, |u i| ≤ 2)
    (s : Finset (Fin n)) (k : ℕ) :
    |(∏ i ∈ s, (X^2 - C (u i) * X + 1 : ℝ[X])).coeff k| ≤ 4 ^ s.card := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, coeff_one]
    split <;> norm_num
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, mul_comm, coeff_quad]
    have hb (j l : ℕ) :
        |(if j ≤ k then (∏ i ∈ s, (X^2 - C (u i) * X + 1 : ℝ[X])).coeff l else 0)| ≤
          4 ^ s.card := by
      split_ifs <;> first | exact ih _ | simp
    apply (abs_add_le _ _).trans
    apply (add_le_add_left (abs_sub _ _) _).trans
    rw [show (4 : ℝ) ^ (s.card + 1) = 4 ^ s.card + 2 * 4 ^ s.card + 4 ^ s.card by ring, abs_mul]
    exact add_le_add (add_le_add (hb 2 _) (mul_le_mul (hu _) (hb 1 _) (abs_nonneg _) (by norm_num))) (ih _)

theorem body_bound {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ body n) (i : Fin n) :
    |x i| ≤ (4 : ℝ)^n := by
  obtain ⟨u,hu,rfl⟩ := hx
  simpa [coeffVector] using coeff_prod_bound u (fun i => abs_le.mpr (hu i)) Finset.univ (2*n-(i.val+1))

private theorem coeffVector_one (u : Fin 1 → ℝ) : coeffVector 1 u 0 = -u 0 := by
  simp [coeffVector, coeff_X_pow, coeff_one]

theorem body_one : body 1 = {x | -2 ≤ x 0 ∧ x 0 ≤ 2} := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    change -2 ≤ coeffVector 1 u 0 ∧ coeffVector 1 u 0 ≤ 2
    rw [coeffVector_one]
    have h := hu 0
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · intro hx
    change -2 ≤ x 0 ∧ x 0 ≤ 2 at hx
    refine ⟨fun _ => -x 0, fun _ => ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
    funext i
    fin_cases i
    simp [coeffVector_one]

private theorem continuous_prod_coeff {n : ℕ} (s : Finset (Fin n)) (k : ℕ) :
    Continuous (fun u : Fin n → ℝ => (∏ i ∈ s, (X^2 - C (u i) * X + 1 : ℝ[X])).coeff k) := by
  induction s using Finset.induction_on generalizing k with
  | empty => simpa only [Finset.prod_empty] using (continuous_const (y := (1 : ℝ[X]).coeff k))
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi, mul_comm (X^2 - _ + 1), coeff_quad]
    split_ifs <;> fun_prop (disch := assumption)

theorem body_compact (n : ℕ) : IsCompact (body n) :=
  (isCompact_pi_infinite (fun _ : Fin n => isCompact_Icc)).image
    (continuous_pi fun _ => continuous_prod_coeff _ _)
private noncomputable def indexInterval (B a h : ℝ) : Finset ℤ :=
  Finset.Icc ⌈(-B - a) / h⌉ ⌊(B - a) / h⌋

private theorem grid_subset_box {n : ℕ} {S : Set (Fin n → ℝ)} {a h : Fin n → ℝ} {B : ℝ}
    (hS : ∀ x ∈ S, ∀ i, |x i| ≤ B) (hh : ∀ i, 0 < h i) :
    gridPoints S a h ⊆ (Fintype.piFinset fun i => indexInterval B (a i) (h i) : Finset _) := by
  intro z hz
  apply Fintype.mem_piFinset.mpr
  intro i
  have hb := abs_le.mp (hS _ hz i)
  change -B ≤ a i + (z i : ℝ) * h i ∧ a i + (z i : ℝ) * h i ≤ B at hb
  apply Finset.mem_Icc.mpr
  exact ⟨Int.ceil_le.mpr ((div_le_iff₀ (hh i)).mpr (by linarith)),
    Int.le_floor.mpr ((le_div_iff₀ (hh i)).mpr (by linarith))⟩

theorem grid_finite {n : ℕ} {S : Set (Fin n → ℝ)} {a h : Fin n → ℝ} {B : ℝ}
    (hS : ∀ x ∈ S, ∀ i, |x i| ≤ B) (hh : ∀ i, 0 < h i) :
    (gridPoints S a h).Finite :=
  Finset.finite_toSet _ |>.subset (grid_subset_box hS hh)

private theorem indexInterval_bound {B a h : ℝ} (hB : 0 ≤ B) (hh : 0 < h) :
    ((indexInterval B a h).card : ℝ) * h ≤ 2 * B + h := by
  let l := ⌈(-B - a) / h⌉
  let u := ⌊(B - a) / h⌋
  change ((Finset.Icc l u).card : ℝ) * h ≤ _
  by_cases hlu : l ≤ u + 1
  · have hc : ((Finset.Icc l u).card : ℝ) = (u : ℝ) + 1 - (l : ℝ) := by
      exact_mod_cast Int.card_Icc_of_le l u hlu
    have hlow : -B - a ≤ (l : ℝ) * h := (div_le_iff₀ hh).mp (Int.le_ceil _)
    have hupp : (u : ℝ) * h ≤ B - a := (le_div_iff₀ hh).mp (Int.floor_le _)
    rw [hc]
    linarith
  · have hempty : Finset.Icc l u = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty]
    simp
    linarith

theorem grid_box_bound {n : ℕ} {S : Set (Fin n → ℝ)} {a h : Fin n → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hS : ∀ x ∈ S, ∀ i, |x i| ≤ B) (hh : ∀ i, 0 < h i) :
    ((gridPoints S a h).ncard : ℝ) * (∏ i, h i) ≤ ∏ i, (2 * B + h i) := by
  have hc := Set.ncard_le_ncard (grid_subset_box (a := a) hS hh) (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Fintype.card_piFinset] at hc
  have hc' : ((gridPoints S a h).ncard : ℝ) ≤ ∏ i, ((indexInterval B (a i) (h i)).card : ℝ) := by
    exact_mod_cast hc
  calc
    _ ≤ (∏ i, ((indexInterval B (a i) (h i)).card : ℝ)) * ∏ i, h i :=
      mul_le_mul_of_nonneg_right hc' (Finset.prod_nonneg fun i _ => (hh i).le)
    _ = ∏ i, ((indexInterval B (a i) (h i)).card : ℝ) * h i := Finset.prod_mul_distrib.symm
    _ ≤ _ := Finset.prod_le_prod (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hh i).le)
      (fun i _ => indexInterval_bound hB (hh i))
open Filter Topology

/-- After the constant term is split off, all remaining powers are increasing. -/
theorem coarse_power_domination (n : ℕ) {B d D : ℝ} (hB : 0 ≤ B)
    (hd : 1 ≤ d) (hdD : d ≤ D) :
    (d+B)^n/d ≤ (D+B)^n/D + B^n := by
  have hdp : 0 < d := by linarith
  have hDp : 0 < D := hdp.trans_le hdD
  let P (x : ℝ) := ∑ i ∈ Finset.range n, (x+B)^i * B^(n-1-i)
  have hP {x : ℝ} (hx : 0 < x) : (x+B)^n/x = P x + B^n/x := by
    apply (div_eq_iff hx.ne').mpr
    rw [add_mul, div_mul_cancel₀ _ hx.ne']
    exact (geom_sum₂_mul_add x B n).symm
  have hmono : P d ≤ P D := by
    apply Finset.sum_le_sum
    intro i _
    gcongr
  rw [hP hdp, hP hDp]
  have hone : B^n / d ≤ B^n := div_le_self (pow_nonneg hB n) hd
  have hzero : 0 ≤ B^n / D := by positivity
  linarith

/-- Squeezing the optimal discrepancy constant between the lower cubic-grid
example and the uniform box estimate gives leading coefficient one. -/
theorem sharp_squeeze {C : ℝ → ℝ} {m : ℕ} (hm : 0 < m) (B V M : ℝ)
    (hlo : ∀ᶠ D in atTop, D^m - V/D ≤ C D)
    (hhi : ∀ᶠ D in atTop, C D ≤ max M ((D+B)^(m+1)/D + B^(m+1) + V)) :
    Tendsto (fun D => C D / D^m) atTop (𝓝 1) := by
  have ht : Tendsto (fun D : ℝ => D^m) atTop atTop := tendsto_pow_atTop hm.ne'
  have ht' : Tendsto (fun D : ℝ => D^(m+1)) atTop atTop :=
    tendsto_pow_atTop (Nat.succ_ne_zero _)
  have hLo : Tendsto (fun D : ℝ => 1 - V/D^(m+1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (ht'.const_div_atTop V)
  have hbase : Tendsto (fun D : ℝ => 1 + B/D) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_id.const_div_atTop B)
  have hHi : Tendsto (fun D : ℝ => max (M/D^m)
      ((1+B/D)^(m+1) + (B^(m+1)+V)/D^m)) atTop (𝓝 1) := by
    simpa using (ht.const_div_atTop M).max ((hbase.pow (m+1)).add (ht.const_div_atTop (B^(m+1)+V)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo hHi
  · filter_upwards [hlo, eventually_gt_atTop (0 : ℝ)] with D h hD
    apply (le_div_iff₀ (pow_pos hD m)).2
    calc
      _ = D^m - V/D := by field_simp; ring
      _ ≤ _ := h
  · filter_upwards [hhi, eventually_gt_atTop (0 : ℝ)] with D h hD
    have hu : ((D+B)^(m+1)/D + B^(m+1)+V) / D^m =
        (1+B/D)^(m+1) + (B^(m+1)+V)/D^m := by
      rw [show 1+B/D = (D+B)/D by field_simp, div_pow]
      field_simp
      ring
    rw [← hu]
    rcases le_total M ((D+B)^(m+1)/D + B^(m+1) + V) with l | l
    · exact (div_le_div_of_nonneg_right (h.trans_eq (max_eq_right l)) (by positivity)).trans (le_max_right _ _)
    · exact (div_le_div_of_nonneg_right (h.trans_eq (max_eq_left l)) (by positivity)).trans (le_max_left _ _)


private theorem le_mesh {m : ℕ} (h : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    h i ≤ mesh h := Finset.le_sup' h (Finset.mem_univ i)

private theorem mesh_pos {m : ℕ} {h : Fin (m + 1) → ℝ} (hh : ∀ i, 0 < h i) :
    0 < mesh h := (hh 0).trans_le (le_mesh h 0)

private theorem mesh_const (m : ℕ) (D : ℝ) : mesh (fun _ : Fin (m+1) => D) = D := by
  simp [mesh]

private theorem errors_mono {m : ℕ} (S : Set (Fin (m+1) → ℝ)) : Monotone (errors S) := by
  intro a b hab e he
  rcases he with (rfl | ⟨x,h,hh,hm,rfl⟩)
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨x,h,hh,hm.trans hab,rfl⟩

private theorem upper_grid {m : ℕ} {S : Set (Fin (m+1) → ℝ)} {B : ℝ}
    (hB : 0 ≤ B) (hS : ∀ x ∈ S, ∀ i, |x i| ≤ B)
    (a h : Fin (m+1) → ℝ) (hh : ∀ i, 0 < h i) (hd : 1 ≤ mesh h) :
    discrepancy S a h ≤ (mesh h + 2*B)^(m+1) / mesh h + (MeasureTheory.volume S).toReal := by
  let v := (MeasureTheory.volume S).toReal
  let L := ((gridPoints S a h).ncard : ℝ) * ∏ i, h i
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  have hL : 0 ≤ L := mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => (hh i).le)
  have hbox : L ≤ (mesh h + 2*B)^(m+1) := by
    refine (grid_box_bound hB hS hh (a := a)).trans ?_
    calc
      _ ≤ ∏ _i : Fin (m+1), (mesh h + 2*B) := by
        apply Finset.prod_le_prod
        · intro i _; linarith [hh i]
        · intro i _; linarith [le_mesh h i]
      _ = _ := by simp
  have hd' := mesh_pos hh
  have hvd : v ≤ v * mesh h := le_mul_of_one_le_right hv hd
  change |L-v| / mesh h ≤ _ + v
  apply (div_le_iff₀ hd').mpr
  rw [add_mul, div_mul_cancel₀ _ hd'.ne']
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem errors_bound {m : ℕ} {S : Set (Fin (m+1) → ℝ)} {B M D : ℝ}
    (hB : 0 ≤ B) (hS : ∀ x ∈ S, ∀ i, |x i| ≤ B)
    (hM : M ∈ upperBounds (errors S 1)) :
    max M ((D + 2*B)^(m+1)/D + (2*B)^(m+1) + (MeasureTheory.volume S).toReal)
      ∈ upperBounds (errors S D) := by
  intro e he
  by_cases hf : e ∈ errors S 1
  · exact (hM hf).trans (le_max_left _ _)
  rcases he with (rfl | ⟨a,h,hh,hd,rfl⟩)
  · exact (hf (Set.mem_insert _ _)).elim
  have hg : 1 ≤ mesh h := by
    by_contra! hlt
    exact hf (Set.mem_insert_of_mem _ ⟨a,h,hh,hlt.le,rfl⟩)
  apply le_trans _ (le_max_right _ _)
  have hu := upper_grid hB hS a h hh hg
  have hc := coarse_power_domination (m+1) (by positivity : 0 ≤ 2*B) hg hd
  linarith

private theorem best_lower {m : ℕ} {S : Set (Fin (m+1) → ℝ)} {B D : ℝ}
    (hS : ∀ x ∈ S, ∀ i, |x i| ≤ B) (hN : S.Nonempty) (hD : 0 < D)
    (hbd : BddAbove (errors S D)) :
    D^m - (MeasureTheory.volume S).toReal/D ≤ best S D := by
  obtain ⟨a,ha⟩ := hN
  let h := fun _ : Fin (m+1) => D
  have hh : ∀ i, 0 < h i := fun _ => hD
  have hd : mesh h = D := mesh_const m D
  have hz : 0 ∈ gridPoints S a h := by simpa [gridPoints] using ha
  have hc : 1 ≤ (gridPoints S a h).ncard := (Set.ncard_pos (grid_finite hS hh)).mpr ⟨0,hz⟩
  have hr : (1 : ℝ) ≤ (gridPoints S a h).ncard := by exact_mod_cast hc
  have he : discrepancy S a h ∈ errors S D := Set.mem_insert_of_mem _ ⟨a,h,hh,hd.le,rfl⟩
  apply le_trans _ (le_csSup hbd he)
  unfold discrepancy
  rw [hd, le_div_iff₀ hD, sub_mul, div_mul_cancel₀ _ hD.ne']
  have hp : (∏ i, h i) = D^(m+1) := by simp [h]
  rw [hp, ← pow_succ]
  exact (sub_le_sub_right (le_mul_of_one_le_left (pow_nonneg hD.le _) hr) _).trans
    (le_abs_self _)

private theorem generic_best {m : ℕ} {S : Set (Fin (m+1) → ℝ)} {B : ℝ}
    (hB : 0 ≤ B) (hS : ∀ x ∈ S, ∀ i, |x i| ≤ B)
    (hf : BddAbove (errors S 1)) :
    (∀ D : ℝ, BddAbove (errors S D)) ∧
    (0 < m → S.Nonempty → Filter.Tendsto (fun D => best S D / D^m)
      Filter.atTop (nhds 1)) := by
  obtain ⟨M,hM⟩ := hf
  have bd (D : ℝ) : BddAbove (errors S D) := by
    exact ⟨_, errors_bound hB hS hM (D := D)⟩
  refine ⟨bd, fun hm hn => sharp_squeeze hm (2*B) (MeasureTheory.volume S).toReal M ?_ ?_⟩
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with D hD
    exact best_lower hS hn hD (bd D)
  · apply Filter.Eventually.of_forall
    intro D
    exact csSup_le ⟨0,Set.mem_insert _ _⟩ (errors_bound hB hS hM (D := D))

end OMA.S_mo_302352
