import Mathlib

/-!
# OEIS A113703: retrograde trajectory of 10 under k -> A111273(k)

Source: https://oeis.org/A113703
Credit: @max-otc

A111273(n) (n ≥ 1) is the smallest divisor of the triangular number n(n+1)/2 not already among A111273(1..n-1).
The trajectory t starts at t 0 = 10 (offset 0), and t (k+1) is the index m ≥ 1 with A111273(m) = t k (retrograde step).
Claim (conjecture): the sequence t is not periodic, stated as: there is no p > 0 with t (n+p) = t n for all n.
Since the map is injective, purely periodic and eventually periodic coincide.
-/

namespace OMA.S_oeis_a113703

/-- One step of building the list of terms of A111273: append the smallest divisor of T(len+1) not yet in the list. -/
noncomputable def step (l : List ℕ) : List ℕ :=
  l ++ [sInf {d : ℕ | 0 < d ∧ d ∣ (l.length + 1) * (l.length + 2) / 2 ∧ d ∉ l}]

/-- The list of the first n terms A111273(1), ..., A111273(n). -/
noncomputable def L (n : ℕ) : List ℕ := step^[n] []

/-- A111273(n) for n ≥ 1. -/
noncomputable def A (n : ℕ) : ℕ := (L n).getD (n - 1) 0

/-- Retrograde trajectory of 10: t 0 = 10, t (k+1) is the least m ≥ 1 with A m = t k. -/
noncomputable def t : ℕ → ℕ
  | 0 => 10
  | k + 1 => sInf {m : ℕ | 0 < m ∧ A m = t k}


end OMA.S_oeis_a113703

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

private theorem unused_divisor_mem (n : ℕ) :
    let S : Set ℕ := {d | 0 < d ∧ d ∣ (n + 1) * (n + 2) / 2 ∧ d ∉ L n}
    sInf S ∈ S := by
  refine Nat.sInf_mem (s := {d | 0 < d ∧ d ∣ (n + 1) * (n + 2) / 2 ∧ d ∉ L n}) ?_
  refine ⟨(n + 1) * (n + 2) / 2, ?_, dvd_refl _, ?_⟩
  · rw [growth]
    omega
  · intro h
    have hb := (prefix_length_and_bound n).2 _ h
    rw [growth] at hb
    omega

theorem prefix_nodup (n : ℕ) : (L n).Nodup := by
  induction n with
  | zero => simp [L]
  | succ n ih =>
    have hs : L (n + 1) = step (L n) := by simp [L, Function.iterate_succ_apply']
    rw [hs]
    unfold step
    rw [(prefix_length_and_bound n).1]
    rw [← List.concat_eq_append]
    exact (List.nodup_concat _ _).mpr ⟨(unused_divisor_mem n).2.2, ih⟩

theorem greedy_value_positive (n : ℕ) : 0 < A (n + 1) := by
  have hs : L (n + 1) = step (L n) := by simp [L, Function.iterate_succ_apply']
  unfold A
  rw [Nat.add_sub_cancel, hs]
  unfold step
  rw [(prefix_length_and_bound n).1]
  rw [List.getD_append_right _ _ _ _ (by rw [(prefix_length_and_bound n).1])]
  rw [(prefix_length_and_bound n).1, Nat.sub_self]
  exact (unused_divisor_mem n).1

theorem mem_prefix_of_le {m n d : ℕ} (hmn : m ≤ n) (h : d ∈ L m) : d ∈ L n := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    have hs : L (n + 1) = step (L n) := by simp [L, Function.iterate_succ_apply']
    rw [hs]
    exact List.mem_append.mpr (Or.inl ih)

theorem greedy_value_mem_prefix {m : ℕ} (hm : 0 < m) : A m ∈ L m := by
  have hn : m - 1 < (L m).length := by
    rw [(prefix_length_and_bound m).1]
    omega
  unfold A
  rw [List.getD_eq_getElem (L m) 0 hn]
  exact List.getElem_mem _

end OMA.S_oeis_a113703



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

theorem OMA.S_oeis_a113703.appears_by_twice_value_minus_one
    (k : ℕ) (hk : 0 < k) : ∃ m, 0 < m ∧ m ≤ 2 * k - 1 ∧ OMA.S_oeis_a113703.A m = k :=
  OMA.S_oeis_a113703.appears_by_twice_sub_one
    (fun n => (OMA.S_oeis_a113703.prefix_length_and_bound n).1) k hk

#print axioms OMA.S_oeis_a113703.appears_by_twice_value_minus_one

namespace OMA.S_oeis_a113703

/-- The inverse trajectory never uses the empty-set fallback of `sInf`. -/
theorem trajectory_positive (k : ℕ) : 0 < t k := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨m, hm, _, heq⟩ := appears_by_twice_value_minus_one (t k) ih
    have h : ({m : ℕ | 0 < m ∧ A m = t k} : Set ℕ).Nonempty := ⟨m, hm, heq⟩
    change 0 < sInf ({m : ℕ | 0 < m ∧ A m = t k} : Set ℕ)
    exact (Nat.sInf_mem h).1

end OMA.S_oeis_a113703

#print axioms OMA.S_oeis_a113703.trajectory_positive
