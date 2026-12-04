import OMAStatements.S_mo_98861

-- Credit: @saphitv
namespace OMA.WeakProgression

open OMA.S_mo_98861

/-- A variable-letter line in the Hales–Jewett cube becomes an ordinary
arithmetic progression after taking the sum of its letters. -/
private lemma finite_mono_wap (k : ℕ) :
    ∃ B : ℕ, ∀ (N : ℕ) (color : ℕ → Bool), B ≤ N → HasMonoWAP k N color := by
  classical
  obtain ⟨ι, _, hj⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) Bool
  let B := 1 + Fintype.card ι * k
  refine ⟨B, fun N color hN => ?_⟩
  let coloring : (ι → Fin k) → Bool := fun word => color (1 + ∑ j, (word j).val)
  obtain ⟨line, b, mono⟩ := hj coloring
  let wild : Finset ι := Finset.univ.filter (fun j => line.idxFun j = none)
  let d := wild.card
  have hd : 0 < d := by
    apply Finset.card_pos.mpr
    obtain ⟨j, hj⟩ := line.proper
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let x : Fin k → ℕ := fun i => 1 + ∑ j, (line i j).val
  let a := 1 + ∑ j ∈ wildᶜ, ((line.idxFun j).map Fin.val).getD 0
  have hx (i : Fin k) : x i = a + d * i.val := by
    change 1 + (∑ j, (line i j).val) = a + wild.card * i.val
    rw [← Finset.sum_add_sum_compl wild]
    have h₁ : ∑ j ∈ wild, (line i j).val = wild.card * i.val := by
      apply Finset.sum_const_nat
      intro j hj
      rw [line.apply_none _ _ (Finset.mem_filter.mp hj).2]
    have h₂ : ∑ j ∈ wildᶜ, (line i j).val =
        ∑ j ∈ wildᶜ, ((line.idxFun j).map Fin.val).getD 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : line.idxFun j ≠ none := by simpa [wild] using hj
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists.mp hj'
      rw [line.apply_some (x := i) hv.symm]
      simp [← hv]
    rw [h₁, h₂]
    omega
  refine ⟨x, d, b, ?_, ?_, ?_⟩
  · intro i j hij
    rw [hx, hx]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hij hd) _
  · intro i
    refine ⟨by dsimp [x]; omega, ?_, mono i⟩
    apply le_trans _ hN
    dsimp [B, x]
    exact Nat.add_le_add_left (Finset.sum_le_card_nsmul _ _ _ fun j _ => (line i j).isLt.le) _
  · intro i j hij
    right
    rw [hx, hx, hij, Nat.mul_add, Nat.mul_one]
    omega

end OMA.WeakProgression

open OMA.WeakProgression OMA.S_mo_98861

theorem OMA.solution : type_of% @OMA.S_mo_98861.main := by
  intro k t _ _
  obtain ⟨B, hB⟩ := finite_mono_wap k
  refine ⟨B, fun N color b avoid => ?_⟩
  have hN : N ≤ B := by
    by_contra! h
    exact avoid (hB N color h.le)
  exact (Finset.card_filter_le _ _).trans (by simpa using hN)
