import FormalConjectures.ErdosProblems.«270»

/-!
A telescoping representation of the monotone factorial series in Erdős Problem 270.
The order parameter k represents the original value k+2.
-/

namespace OMA.FactorialTelescoping

open Filter Finset
open scoped Topology BigOperators

/-- The term at index n for order k+2. -/
noncomputable def term (n k : ℕ) : ℝ :=
  (n.factorial : ℝ) / (n+k+2).factorial

/-- The exact infinite tail when the order remains at k+2. -/
noncomputable def potential (n k : ℕ) : ℝ :=
  (n.factorial : ℝ) / (((k : ℝ)+1) * (n+k+1).factorial)

/-- The decrease in the next potential caused by changing the order. -/
noncomputable def jump (g : ℕ → ℕ) (n : ℕ) : ℝ :=
  potential (n+1) (g n) - potential (n+1) (g (n+1))

theorem term_eq_product (n k : ℕ) :
    (∏ i ∈ Icc (n+1) (n+k), (i : ℝ))⁻¹ =
      (n.factorial : ℝ) / (n+k).factorial := by
  have hp : (n.factorial : ℝ) * (∏ i ∈ Icc (n+1) (n+k), (i : ℝ)) =
      ((n+k).factorial : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
        have hins : Icc (n+1) (n+k.succ) =
            insert (n+k+1) (Icc (n+1) (n+k)) := by
          ext i
          simp only [mem_Icc, mem_insert, Nat.succ_eq_add_one]
          omega
        have hnot : n+k+1 ∉ Icc (n+1) (n+k) := by simp
        rw [hins, prod_insert hnot, show n+k.succ = (n+k)+1 by omega,
          Nat.factorial_succ, Nat.cast_mul]
        rw [← ih]
        ring
  rw [← hp, div_mul_eq_div_div, div_self (by positivity), one_div]

theorem term_eq_potential_sub (n k : ℕ) :
    term n k = potential n k - potential (n+1) k := by
  unfold term potential
  rw [show n+1+k+1 = n+k+2 by omega, Nat.factorial_succ n]
  have hden : ((n+k+2).factorial : ℝ) =
      ((n : ℝ) + k + 2) * (n+k+1).factorial := by
    rw [show n+k+2 = (n+k+1).succ by omega, Nat.factorial_succ]
    push_cast
    ring
  rw [hden]
  push_cast
  field_simp
  ring

theorem potential_nonneg (n k : ℕ) : 0 ≤ potential n k := by
  unfold potential
  positivity

theorem potential_antitone (n : ℕ) : Antitone (potential n) := by
  intro a b hab
  have h1 : (a : ℝ)+1 ≤ (b : ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hab 1
  have h2 : ((n+a+1).factorial : ℝ) ≤ ((n+b+1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (show n+a+1 ≤ n+b+1 by omega)
  unfold potential
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul h1 h2 (by positivity) (by positivity))

theorem potential_le_inv (n k : ℕ) : potential n k ≤ 1 / ((n : ℝ)+1) := by
  calc
    potential n k ≤ potential n 0 := potential_antitone n (Nat.zero_le _)
    _ = 1 / ((n : ℝ)+1) := by
      simp only [potential, Nat.cast_zero, zero_add, one_mul, add_zero, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp

theorem sum_constant_order (N K m : ℕ) :
    (∑ i ∈ range m, term (N+i) K) = potential N K - potential (N+m) K := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [sum_range_succ, ih, term_eq_potential_sub, show N+m.succ = (N+m)+1 by omega]
      ring

theorem jump_zero_of_eq (g : ℕ → ℕ) (n : ℕ) (h : g n = g (n+1)) :
    jump g n = 0 := by simp [jump, h]

theorem jump_nonneg {g : ℕ → ℕ} (hg : Monotone g) (n : ℕ) : 0 ≤ jump g n :=
  sub_nonneg.mpr (potential_antitone _ (hg (by omega : n ≤ n+1)))

/-- The finite exact identity keeps track of the potential at both ends. -/
theorem sum_terms_and_jumps (g : ℕ → ℕ) (N m : ℕ) :
    (∑ i ∈ range m, (term (N+i) (g (N+i)) + jump g (N+i))) =
      potential N (g N) - potential (N+m) (g (N+m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [sum_range_succ, ih, term_eq_potential_sub, jump, show N+m.succ = (N+m)+1 by omega]
      ring

/-- The tail equals its initial factorial potential minus a convergent sum of jumps. -/
theorem tail_identity {g : ℕ → ℕ} (hg : Monotone g) (N : ℕ) :
    Summable (fun i : ℕ => jump g (N+i)) ∧
    HasSum (fun i : ℕ => term (N+i) (g (N+i)))
      (potential N (g N) - ∑' i : ℕ, jump g (N+i)) := by
  have hT : ∀ i : ℕ, 0 ≤ term (N+i) (g (N+i)) := fun _ => by unfold term; positivity
  have hJ : ∀ i : ℕ, 0 ≤ jump g (N+i) := fun i => jump_nonneg hg (N+i)
  have hsum (m : ℕ) :
      (∑ i ∈ range m, (term (N+i) (g (N+i)) + jump g (N+i))) ≤ potential N (g N) := by
    rw [sum_terms_and_jumps]
    exact sub_le_self _ (potential_nonneg _ _)
  have hj : Summable (fun i : ℕ => jump g (N+i)) :=
    summable_of_sum_range_le hJ fun m => (sum_le_sum fun i _ => le_add_of_nonneg_left (hT i)).trans (hsum m)
  have hlim : Tendsto (fun m : ℕ => potential (N+m) (g (N+m))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => potential_nonneg _ _) ?_
    intro m
    refine (potential_le_inv _ _).trans (one_div_le_one_div_of_le (by positivity) ?_)
    exact_mod_cast (show m + 1 ≤ (N+m)+1 by omega)
  have hall : HasSum (fun i : ℕ => term (N+i) (g (N+i)) + jump g (N+i)) (potential N (g N)) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => add_nonneg (hT i) (hJ i)) _).2
    simpa only [sum_terms_and_jumps, sub_zero] using tendsto_const_nhds.sub hlim
  refine ⟨hj, ?_⟩
  simpa only [add_sub_cancel_right] using hall.sub hj.hasSum

/-- The tail of the original product-form series has the same exact decomposition. -/
theorem series_eq_potential_sub_jumps {g : ℕ → ℕ} (hg : Monotone g) :
    Erdos270.series (fun n => g n+2) =
      potential 1 (g 1) - ∑' i : ℕ, jump g (1+i) := by
  unfold Erdos270.series
  rw [← (tail_identity hg 1).2.tsum_eq]
  apply tsum_congr
  intro i
  simpa only [term, Nat.add_comm 1 i, Nat.add_assoc] using term_eq_product (i+1) (g (i+1)+2)

/-- The factorial potential is a rational upper bound for every monotone tail. -/
theorem tail_le_potential {g : ℕ → ℕ} (hg : Monotone g) (N : ℕ) :
    (∑' i : ℕ, term (N+i) (g (N+i))) ≤ potential N (g N) := by
  rw [(tail_identity hg N).2.tsum_eq]
  exact sub_le_self _ (tsum_nonneg fun i => jump_nonneg hg (N+i))

/-- Split the original series after N terms. The prefix and the initial
potential are rational, regardless of how small the original early orders are. -/
theorem series_eq_rat_sub_jumps {f : ℕ → ℕ} (hf : Monotone f) (N : ℕ)
    (hN : 2 ≤ f (N+1)) :
    Summable (fun i : ℕ => jump (fun n => f n-2) (N+1+i)) ∧
    ∃ q : ℚ, Erdos270.series f = (q : ℝ) -
      ∑' i : ℕ, jump (fun n => f n-2) (N+1+i) := by
  let g (n : ℕ) := f n - 2
  let a (i : ℕ) : ℝ := (∏ j ∈ Icc (i+2) (i+1+f (i+1)), (j : ℝ))⁻¹
  have hg : Monotone g := fun _ _ hij => Nat.sub_le_sub_right (hf hij) 2
  have hterm (i : ℕ) : a (i+N) = term (N+1+i) (g (N+1+i)) := by
    have hlarge : 2 ≤ f (N+1+i) := hN.trans (hf (by omega))
    have horder : g (N+1+i)+2 = f (N+1+i) := Nat.sub_add_cancel hlarge
    dsimp only [a]
    rw [show i+N+2 = (i+N+1)+1 by omega, term_eq_product,
      show i+N+1 = N+1+i by omega]
    unfold term
    rw [← horder]
    simp only [Nat.add_assoc]
  have ht : HasSum (fun i => a (i+N))
      (potential (N+1) (g (N+1)) - ∑' i : ℕ, jump g (N+1+i)) := by
    simp_rw [hterm]
    exact (tail_identity hg (N+1)).2
  have hs : Summable a := ht.summable.comp_nat_add
  let r : ℚ := ∑ i ∈ range N, (∏ j ∈ Icc (i+2) (i+1+f (i+1)), (j : ℚ))⁻¹
  let p : ℚ := ((N+1).factorial : ℚ) /
    (((g (N+1) : ℚ)+1) * (N+1+g (N+1)+1).factorial)
  refine ⟨(tail_identity hg (N+1)).1, r+p, ?_⟩
  change (∑' i : ℕ, a i) = ((r+p : ℚ) : ℝ) - ∑' i : ℕ, jump g (N+1+i)
  rw [← hs.sum_add_tsum_nat_add N, ht.tsum_eq]
  simp only [r, p, a, potential, Rat.cast_add, Rat.cast_sum, Rat.cast_inv, Rat.cast_prod,
    Rat.cast_natCast, Rat.cast_div, Rat.cast_mul, Rat.cast_one]
  ring

/-- For the monotone unbounded case, irrationality is exactly the
irrationality of the convergent sum supported at strict increases of f. -/
theorem irrational_iff_jump_sum {f : ℕ → ℕ} (hf : Monotone f)
    (hunbounded : Tendsto f atTop atTop) :
    ∃ N : ℕ, Summable (fun i : ℕ => jump (fun n => f n-2) (N+1+i)) ∧
      (Irrational (Erdos270.series f) ↔
        Irrational (∑' i : ℕ, jump (fun n => f n-2) (N+1+i))) := by
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hunbounded 2
  obtain ⟨hs, q, hq⟩ := series_eq_rat_sub_jumps hf N (hN _ (by omega))
  exact ⟨N, hs, by rw [hq]; exact irrational_ratCast_sub_iff⟩

#print axioms sum_constant_order
#print axioms sum_terms_and_jumps
#print axioms tail_identity
#print axioms series_eq_potential_sub_jumps
#print axioms tail_le_potential
#print axioms series_eq_rat_sub_jumps
#print axioms irrational_iff_jump_sum
end OMA.FactorialTelescoping
