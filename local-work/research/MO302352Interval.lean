import Mathlib

namespace OMA.S_mo_302352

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

theorem interval_volume :
    (MeasureTheory.volume {x : Fin 1 → ℝ | -2 ≤ x 0 ∧ x 0 ≤ 2}).toReal = 4 := by
  have hs : {x : Fin 1 → ℝ | -2 ≤ x 0 ∧ x 0 ≤ 2} =
      Set.Icc (fun _ => -2) (fun _ => 2) := by
    ext x
    change _ ↔ (∀ i, -2 ≤ x i) ∧ (∀ i, x i ≤ 2)
    simp [Fin.forall_fin_one]
  rw [hs, Real.volume_Icc_pi_toReal (by intro i; norm_num)]
  norm_num

theorem interval_count_bounds (a h : Fin 1 → ℝ) (hh : ∀ i, 0 < h i) :
    let S := {x : Fin 1 → ℝ | -2 ≤ x 0 ∧ x 0 ≤ 2}
    4 / h 0 - 1 ≤ ((gridPoints S a h).ncard : ℝ) ∧
      ((gridPoints S a h).ncard : ℝ) ≤ 4 / h 0 + 1 := by
  dsimp only
  let L := (-2 - a 0) / h 0
  let U := (2 - a 0) / h 0
  have hLU : L ≤ U := (div_le_div_iff_of_pos_right (hh 0)).mpr (by linarith)
  let I := Finset.Icc ⌈L⌉ ⌊U⌋
  have hs : (gridPoints {x : Fin 1 → ℝ | -2 ≤ x 0 ∧ x 0 ≤ 2} a h) =
      (Fintype.piFinset (fun _ : Fin 1 => I) : Finset _) := by
    ext z
    change (-2 ≤ a 0 + (z 0 : ℝ) * h 0 ∧ a 0 + (z 0 : ℝ) * h 0 ≤ 2) ↔
        z ∈ Fintype.piFinset _
    rw [Fintype.mem_piFinset, Fin.forall_fin_one, Finset.mem_Icc]
    rw [Int.ceil_le, Int.le_floor, div_le_iff₀ (hh 0), le_div_iff₀ (hh 0)]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  have hgap : ⌈L⌉ ≤ ⌊U⌋ + 1 := by
    apply Int.ceil_le.mpr
    push_cast
    exact hLU.trans (Int.lt_floor_add_one U).le
  have hc : (I.card : ℝ) = (⌊U⌋ : ℝ) + 1 - (⌈L⌉ : ℝ) := by
    exact_mod_cast Int.card_Icc_of_le ⌈L⌉ ⌊U⌋ hgap
  have hlen : U - L = 4 / h 0 := by dsimp [U, L]; ring
  rw [hs, Set.ncard_coe_finset, Fintype.card_piFinset, Fin.prod_univ_one, hc, ← hlen]
  constructor <;> linarith [Int.floor_le U, Int.lt_floor_add_one U, Int.le_ceil L,
    Int.ceil_lt_add_one L]

theorem interval_discrepancy_le_one (a h : Fin 1 → ℝ) (hh : ∀ i, 0 < h i) :
    discrepancy {x : Fin 1 → ℝ | -2 ≤ x 0 ∧ x 0 ≤ 2} a h ≤ 1 := by
  have hm : mesh h = h 0 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun i _ => by obtain rfl : i = 0 := Fin.ext (by omega); exact le_rfl
    · exact Finset.le_sup' h (Finset.mem_univ 0)
  rw [discrepancy, hm, Fin.prod_univ_one, interval_volume, div_le_iff₀ (hh 0), one_mul, abs_le]
  obtain ⟨hl, hu⟩ := interval_count_bounds a h hh
  have hl' := mul_le_mul_of_nonneg_right hl (hh 0).le
  have hu' := mul_le_mul_of_nonneg_right hu (hh 0).le
  rw [sub_mul, div_mul_cancel₀ _ (hh 0).ne', one_mul] at hl'
  rw [add_mul, div_mul_cancel₀ _ (hh 0).ne', one_mul] at hu'
  exact ⟨by linarith, by linarith⟩

end OMA.S_mo_302352
#print axioms OMA.S_mo_302352.interval_discrepancy_le_one
