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

#print axioms OMA.S_oeis_a113703.prefix_nodup
#print axioms OMA.S_oeis_a113703.greedy_value_positive

#print axioms OMA.S_oeis_a113703.greedy_value_mem_prefix
