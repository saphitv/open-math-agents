import Mathlib

namespace OMA.S_mo_302352

def gridPoints {n : ℕ} (S : Set (Fin n → ℝ)) (a h : Fin n → ℝ) : Set (Fin n → ℤ) :=
  {z | (fun i => a i + (z i : ℝ) * h i) ∈ S}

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

end OMA.S_mo_302352

#print axioms OMA.S_mo_302352.grid_box_bound
