import OMAStatements.S_oeis_a281256

namespace OMA.S_oeis_a281256

private theorem even_factor {d e : ℕ} (hd : 1 < d) (h : d ∣ 2^e) : 2 ∣ d := by
  obtain ⟨k, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  cases k with
  | zero => simp at hd
  | succ k => simp [pow_succ]

private theorem no_trapezoid (r j m : ℕ) (hj : 2 ≤ j) (hm : j ≤ m) :
    2^r + j*(j-1)/2 ≠ j*m := by
  intro he
  let b := 2*m+1-j
  have hb : b + j = 2*m+1 := by dsimp [b]; omega
  have hpred : j-1+1=j := by omega
  have hdiv := Nat.div_mul_cancel (j.even_mul_pred_self.two_dvd)
  have hprod : 2^(r+1) = j*b := by
    rw [pow_succ]
    nlinarith [congrArg (j * ·) hb, congrArg (j * ·) hpred]
  have h₁ := even_factor hj (show j ∣ 2^(r+1) by rw [hprod]; exact dvd_mul_right _ _)
  have h₂ := even_factor (d := b) (by omega) (show b ∣ 2^(r+1) by rw [hprod]; exact dvd_mul_left _ _)
  omega

theorem pow_survives (r : ℕ) : surv (2^r) := by
  have hp : 0 < (2:ℕ)^r := by positivity
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  change 2^r ∈ S (2^r)
  rw [hn, S]
  split_ifs with he
  · obtain ⟨m, _, j, hj, h⟩ := he
    exact (no_trapezoid r j m (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2 (hn ▸ h)).elim
  · exact Finset.mem_insert_self _ _

private theorem persist {k n : ℕ} (h : surv k) (hle : k ≤ n) : k ∈ S n := by
  induction n, hle using Nat.le_induction with
  | base => exact h
  | succ n _ ih => rw [S]; split_ifs <;> simp [ih]

private theorem bound {k n : ℕ} (h : k ∈ S n) : k ≤ n := by
  induction n with
  | zero => simp [S] at h
  | succ n ih =>
    rw [S] at h
    split_ifs at h with hc
    · exact (ih h).trans (by omega)
    · rcases Finset.mem_insert.mp h with rfl | h
      · exact le_rfl
      · exact (ih h).trans (by omega)

theorem double_minus_one_struck {k : ℕ} (hk : 2 ≤ k) (h : surv k) : ¬ surv (2*k-1) := by
  let n := 2*k-2
  have he : 2*k-1 = n+1 := by dsimp [n]; omega
  change 2*k-1 ∉ S (2*k-1)
  rw [he, S, if_pos]
  · intro hmem
    have := bound hmem
    omega
  · refine ⟨k, persist h (by dsimp [n]; omega), 2, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, ?_⟩
    dsimp [n]
    omega

private theorem singleton_of_neighbors {p : ℕ} (hp : 0 < p)
    (hs : surv p) (hl : ¬ surv (p-1)) (hr : ¬ surv (p+1)) : isRunStart 1 p := by
  exact ⟨hp, hl, by simpa using hs, hr⟩

theorem singleton_pair (r : ℕ) :
    isRunStart 1 (2^(r+2)) ∨ isRunStart 1 (2^(r+3)) := by
  let q := (2:ℕ)^r
  have hq : 0 < q := by dsimp [q]; positivity
  have h2 : surv (q*2) := by simpa [q, pow_succ] using pow_survives (r+1)
  have h4 : surv (q*4) := by simpa [q, pow_succ, mul_assoc] using pow_survives (r+2)
  have h8 : surv (q*8) := by simpa [q, pow_succ, mul_assoc] using pow_survives (r+3)
  have h4l := double_minus_one_struck (by omega : 2 ≤ q*2) h2
  have h8l := double_minus_one_struck (by omega : 2 ≤ q*4) h4
  suffices isRunStart 1 (q*4) ∨ isRunStart 1 (q*8) by
    simpa [q, pow_succ, mul_assoc] using this
  by_cases h : surv (q*4+1)
  · right
    have hh := double_minus_one_struck (by omega : 2 ≤ q*4+1) h
    apply singleton_of_neighbors (by omega) h8
    · rwa [show 2*(q*4)-1 = q*8-1 by omega] at h8l
    · rwa [show 2*(q*4+1)-1 = q*8+1 by omega] at hh
  · left
    apply singleton_of_neighbors (by omega) h4 _ h
    rwa [show 2*(q*2)-1 = q*4-1 by omega] at h4l

theorem singleton_occurrence (n : ℕ) :
    ∃ a, isRunStart 1 a ∧ ((Finset.range a).filter (fun b => isRunStart 1 b)).card = n-1 := by
  have hinf : (Set.ofPred (isRunStart 1)).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro k
    have h : k < 2^k := Nat.lt_two_pow_self
    rcases singleton_pair k with h₁ | h₂
    · exact ⟨_, h₁, by simp only [pow_succ] at *; omega⟩
    · exact ⟨_, h₂, by simp only [pow_succ] at *; omega⟩
  exact ⟨_, Nat.nth_mem_of_infinite hinf (n-1), by
    rw [← Nat.count_eq_card_filter_range]
    exact Nat.count_nth_of_infinite hinf _⟩

#print axioms singleton_occurrence
end OMA.S_oeis_a281256
