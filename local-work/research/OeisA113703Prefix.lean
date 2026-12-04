namespace OMA.S_oeis_a113703

private theorem growth (n : ℕ) :
    (n + 1) * (n + 2) / 2 = (n * (n + 1)) / 2 + (n + 1) := by
  have h : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-- The greedy list has the stated length, and every chosen term is bounded
by the triangular number at the last index. -/
theorem prefix_length_and_bound (n : ℕ) :
    (L n).length = n ∧ ∀ d ∈ L n, d ≤ n * (n + 1) / 2 := by
  induction n with
  | zero => simp [L]
  | succ n ih =>
    have hs : L (n + 1) = step (L n) := by
      simp [L, Function.iterate_succ_apply']
    rw [hs]
    let T := (n + 1) * (n + 2) / 2
    let S : Set ℕ := {d | 0 < d ∧ d ∣ T ∧ d ∉ L n}
    have hT : T = n * (n + 1) / 2 + (n + 1) := growth n
    have hpos : 0 < T := by omega
    have hnot : T ∉ L n := fun h => by have hb := ih.2 T h; omega
    have hS : S.Nonempty := ⟨T, hpos, dvd_refl _, hnot⟩
    have hchosen : sInf S ∈ S := Nat.sInf_mem hS
    have hb : sInf S ≤ T := Nat.le_of_dvd hpos hchosen.2.1
    have hstep : step (L n) = L n ++ [sInf S] := by
      unfold step S T
      rw [ih.1]
    rw [hstep]
    constructor
    · simp [ih.1]
    · intro d hd
      rcases List.mem_append.mp hd with h | h
      · have hle := ih.2 d h
        change d ≤ T
        omega
      · have hEq : d = sInf S := List.mem_singleton.mp h
        exact hEq ▸ hb

end OMA.S_oeis_a113703
