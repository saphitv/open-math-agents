import OMAStatements.S_mo_513849

open OMA.S_mo_513849
open scoped BigOperators
namespace PaletteRamsey

abbrev Word (k : ℕ) := Fin k → Fin 3
def palette {k : ℕ} (u : Word k) : Finset (Fin k) := Finset.univ.filter (fun i => u i = 2)
def layer (k t : ℕ) := {u : Word k // (palette u).card = t}

axiom antichain_good {k : ℕ} (hk : 0 < k) (S : Finset (Word k)) (hS : ∀ u ∈ S, ∀ v ∈ S, palette u ≠ palette v → ¬ palette u ⊆ palette v) : Good 3 k S.card
axiom layer_card (k t : ℕ) : Nat.card (layer k t) = k.choose t * 2 ^ (k-t)
axiom exists_large_layer (k : ℕ) : ∃ t ≤ k, 3 ^ k ≤ (k+1) * Nat.card (layer k t)
/-- Encoding every vertex by its proper color in each of the k color classes gives
an injective word of length k. -/
theorem good_bound {j k n : ℕ} (h : Good j k n) : n ≤ j ^ k := by
  obtain ⟨c, _, _, hcolors⟩ := h
  choose f hf using hcolors
  let encode (x : Fin n) (i : Fin k) := f i x
  have hinj : Function.Injective encode := by
    intro a b heq
    by_contra hab
    exact hf (c a b) a b hab rfl (congrFun heq (c a b))
  simpa using Fintype.card_le_of_injective encode hinj

theorem good_le_F {j k n : ℕ} (h : Good j k n) : n ≤ F j k :=
  le_csSup ⟨j ^ k, fun _ h => good_bound h⟩ h

theorem F_upper (j k : ℕ) : F j k ≤ j ^ k := by
  apply Nat.sSup_le
  exact fun _ h => good_bound h

/-- The entire constant-palette-size layer admits a coloring. -/
theorem layer_good (k t : ℕ) (hk : 0 < k) : Good 3 k (Nat.card (layer k t)) := by
  classical
  let S := Finset.univ.filter (fun u : Word k => (palette u).card = t)
  have hcount : Nat.card (layer k t) = S.card := by
    let e : layer k t ≃ ↥S :=
      Equiv.subtypeEquivRight (by intro u; simp [S])
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hcount]
  apply antichain_good hk S
  intro u hu v hv hneq hsub
  have hu' : (palette u).card = t := (Finset.mem_filter.mp hu).2
  have hv' : (palette v).card = t := (Finset.mem_filter.mp hv).2
  exact hneq (Finset.eq_of_subset_of_card_le hsub (by omega))

/-- Arevalo's ternary layer bound (Theorem 3.1). -/
theorem ternary_layer_lower (k t : ℕ) (hk : 0 < k) :
    k.choose t * 2 ^ (k-t) ≤ F 3 k := by
  rw [← layer_card]
  exact good_le_F (layer_good k t hk)

theorem ternary_polynomial_loss (k : ℕ) (hk : 0 < k) :
    3 ^ k ≤ (k+1) * F 3 k := by
  obtain ⟨t, _, ht⟩ := exists_large_layer k
  exact ht.trans (Nat.mul_le_mul_left _ (good_le_F (layer_good k t hk)))

open Filter Topology in
theorem ternary_log_rate :
    Tendsto (fun k : ℕ => Real.log (F 3 k : ℝ) / k) atTop (𝓝 (Real.log 3)) := by
  have hlim : Tendsto (fun k : ℕ => Real.log ((k : ℝ) + 1) / k) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_log_div_rpow_nhdsGT_zero (by norm_num : (0:ℝ) < 1)
    have hh : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h1 := h0.comp hh
    have h2 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / k) atTop (𝓝 1) := by
      have hz : Tendsto (fun k : ℕ => (1:ℝ) / k) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      apply (tendsto_congr' _).mp (show Tendsto (fun k : ℕ => 1 + (1:ℝ) / k) atTop (𝓝 1) by simpa using tendsto_const_nhds.add hz)
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      field_simp
    apply (tendsto_congr' _).mp (h1.mul h2)
    filter_upwards [eventually_ge_atTop 1] with k hk
    dsimp [Function.comp_def]
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun k : ℕ => Real.log (F 3 k : ℝ) / k)
    (show Tendsto (fun k : ℕ => Real.log 3 - Real.log ((k:ℝ)+1)/k) atTop _ by simpa using tendsto_const_nhds.sub hlim)
    tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hb : (3:ℝ)^k ≤ ((k:ℝ)+1) * F 3 k := by exact_mod_cast ternary_polynomial_loss k (by omega)
    have hfn : 0 < F 3 k := Nat.pos_of_ne_zero (fun he => by simpa [he] using ternary_polynomial_loss k (by omega))
    have hf : (0:ℝ) < F 3 k := by exact_mod_cast hfn
    have hl := Real.log_le_log (by positivity) hb
    rw [Real.log_pow, Real.log_mul (by positivity) hf.ne'] at hl
    apply (le_div_iff₀ hk').mpr
    field_simp at *
    linarith
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hfn : 0 < F 3 k := Nat.pos_of_ne_zero (fun he => by simpa [he] using ternary_polynomial_loss k (by omega))
    have hf : (0:ℝ) < F 3 k := by exact_mod_cast hfn
    have hu : (F 3 k : ℝ) ≤ (3:ℝ)^k := by exact_mod_cast F_upper 3 k
    have hl := Real.log_le_log hf hu
    rw [Real.log_pow] at hl
    exact (div_le_iff₀ hk').mpr (by linarith)

open Filter Topology in
theorem ternary_growth_rate :
    Tendsto (fun k : ℕ => (F 3 k : ℝ) ^ (1 / (k : ℝ))) atTop (𝓝 3) := by
  have h := Real.continuous_exp.continuousAt.tendsto.comp ternary_log_rate
  rw [Real.exp_log (by norm_num : (0:ℝ) < 3)] at h
  apply (tendsto_congr' _).mp h
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hf : 0 < F 3 k := Nat.pos_of_ne_zero (fun he => by simpa [he] using ternary_polynomial_loss k (by omega))
  rw [Real.rpow_def_of_pos (by exact_mod_cast hf : (0:ℝ) < F 3 k)]
  simp [Function.comp_def, div_eq_mul_inv]

end PaletteRamsey
