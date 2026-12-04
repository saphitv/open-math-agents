import OMAStatements.S_oeis_a113703

namespace OMA.S_oeis_a113703

private def inverseCandidates (n : ℕ) : Set ℕ :=
  {d | 0 < d ∧ d ∣ (n + 1) * (n + 2) / 2 ∧ d ∉ L n}

private theorem inversePrefixStep (hlen : ∀ n, (L n).length = n) (n : ℕ) :
    L (n + 1) = L n ++ [sInf (inverseCandidates n)] := by
  have hs : L (n + 1) = step (L n) := by
    simp [L, Function.iterate_succ_apply']
  rw [hs]
  unfold step inverseCandidates
  rw [hlen]

private theorem inverseTerm (hlen : ∀ n, (L n).length = n) (n : ℕ) :
    A (n + 1) = sInf (inverseCandidates n) := by
  unfold A
  rw [inversePrefixStep hlen n, Nat.add_sub_cancel]
  rw [List.getD_append_right _ _ _ _ (by rw [hlen])]
  simp [hlen, List.getD_eq_getElem?_getD]

private theorem inversePrefixMono (hlen : ∀ n, (L n).length = n)
    {d a b : ℕ} (hab : a ≤ b) (ha : d ∈ L a) : d ∈ L b := by
  induction hab with
  | refl => exact ha
  | step _ ih =>
    rw [inversePrefixStep hlen]
    exact List.mem_append_left _ ih

private theorem inverseIndexOfMem (hlen : ∀ n, (L n).length = n)
    {d b : ℕ} (hd : d ∈ L b) : ∃ m, 0 < m ∧ m ≤ b ∧ A m = d := by
  induction b with
  | zero => simp [L] at hd
  | succ b ih =>
    rw [inversePrefixStep hlen] at hd
    rcases List.mem_append.mp hd with h | h
    · obtain ⟨m, hm, hmb, heq⟩ := ih h
      exact ⟨m, hm, hmb.trans (Nat.le_succ b), heq⟩
    · exact ⟨b + 1, Nat.succ_pos b, le_rfl,
        (inverseTerm hlen b).trans (List.mem_singleton.mp h).symm⟩

/-- Every positive value occurs by the triangular index twice the value minus one. -/
theorem appears_by_twice_sub_one
    (hlen : ∀ n, (L n).length = n)
    (k : ℕ) (hk : 0 < k) : ∃ m, 0 < m ∧ m ≤ 2 * k - 1 ∧ A m = k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
    have hdeadline : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    rw [hdeadline]
    by_cases hseen : j + 1 ∈ L (2 * j)
    · obtain ⟨m, hm, hmb, heq⟩ := inverseIndexOfMem hlen hseen
      exact ⟨m, hm, hmb.trans (Nat.le_succ (2 * j)), heq⟩
    · have hdiv : j + 1 ∣ (2 * j + 1) * (2 * j + 2) / 2 := by
        have hnum : (2 * j + 1) * (2 * j + 2) = ((j + 1) * (2 * j + 1)) * 2 := by ring
        rw [hnum, Nat.mul_div_cancel _ (by decide : 0 < 2)]
        exact dvd_mul_right _ _
      have hcand : j + 1 ∈ inverseCandidates (2 * j) := ⟨Nat.succ_pos j, hdiv, hseen⟩
      have hmin := Nat.sInf_le hcand
      have hchosen := Nat.sInf_mem ⟨j + 1, hcand⟩
      change 0 < sInf (inverseCandidates (2 * j)) ∧
        sInf (inverseCandidates (2 * j)) ∣ (2 * j + 1) * (2 * j + 2) / 2 ∧
        sInf (inverseCandidates (2 * j)) ∉ L (2 * j) at hchosen
      have heq : sInf (inverseCandidates (2 * j)) = j + 1 := by
        by_contra hne
        have hlt : sInf (inverseCandidates (2 * j)) < j + 1 :=
          lt_of_le_of_ne hmin hne
        obtain ⟨m, hm, hmb, heq⟩ := ih _ hlt hchosen.1
        have hmem : A m ∈ L m := by
          obtain ⟨i, rfl⟩ : ∃ i : ℕ, m = i + 1 := ⟨m - 1, by omega⟩
          rw [inverseTerm hlen, inversePrefixStep hlen]
          simp
        rw [heq] at hmem
        exact hchosen.2.2 (inversePrefixMono hlen (by omega) hmem)
      exact ⟨2 * j + 1, Nat.succ_pos _, le_rfl, (inverseTerm hlen _).trans heq⟩

end OMA.S_oeis_a113703
