import Mathlib

namespace OMA.S_mo_302352
open Polynomial

/-- Upper half of the coefficient vector, in descending degree order. -/
noncomputable def coeffVector (n : ℕ) (u : Fin n → ℝ) (j : Fin n) : ℝ :=
  (∏ i, (X^2 - C (u i) * X + 1 : ℝ[X])).coeff (2 * n - (j.val + 1))

/-- The coefficient region Vₙ of DiPippo and Howe, §2.1. Pairing each unit root
with its conjugate gives a factor X² − u X + 1 with −2 ≤ u ≤ 2. -/
def body (n : ℕ) : Set (Fin n → ℝ) :=
  coeffVector n '' {u | ∀ i, u i ∈ Set.Icc (-2 : ℝ) 2}

theorem body_nonempty (n : ℕ) : (body n).Nonempty :=
  ⟨_, (fun _ => 0), fun _ => by norm_num, rfl⟩

private theorem coeff_quad (p : ℝ[X]) (t : ℝ) (k : ℕ) :
    (p * (X^2 - C t * X + 1)).coeff k =
    (if 2 ≤ k then p.coeff (k-2) else 0) -
     t * (if 1 ≤ k then p.coeff (k-1) else 0) + p.coeff k := by
  rw [show p * (X ^ 2 - C t * X + 1) =
    p * X ^ 2 - C t * (p * X ^ 1) + p by ring]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_mul_X_pow']

private theorem coeff_prod_bound {n : ℕ} (u : Fin n → ℝ) (hu : ∀ i, |u i| ≤ 2)
    (s : Finset (Fin n)) (k : ℕ) :
    |(∏ i ∈ s, (X^2 - C (u i) * X + 1 : ℝ[X])).coeff k| ≤ 4 ^ s.card := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, coeff_one]
    split <;> norm_num
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, mul_comm, coeff_quad]
    have hb (j l : ℕ) :
        |(if j ≤ k then (∏ i ∈ s, (X^2 - C (u i) * X + 1 : ℝ[X])).coeff l else 0)| ≤
          4 ^ s.card := by
      split_ifs <;> first | exact ih _ | simp
    apply (abs_add_le _ _).trans
    apply (add_le_add_left (abs_sub _ _) _).trans
    rw [show (4 : ℝ) ^ (s.card + 1) = 4 ^ s.card + 2 * 4 ^ s.card + 4 ^ s.card by ring, abs_mul]
    exact add_le_add (add_le_add (hb 2 _) (mul_le_mul (hu _) (hb 1 _) (abs_nonneg _) (by norm_num))) (ih _)

theorem body_bound {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ body n) (i : Fin n) :
    |x i| ≤ (4 : ℝ)^n := by
  obtain ⟨u,hu,rfl⟩ := hx
  simpa [coeffVector] using coeff_prod_bound u (fun i => abs_le.mpr (hu i)) Finset.univ (2*n-(i.val+1))

private theorem coeffVector_one (u : Fin 1 → ℝ) : coeffVector 1 u 0 = -u 0 := by
  simp [coeffVector, coeff_X_pow, coeff_one]

theorem body_one : body 1 = {x | -2 ≤ x 0 ∧ x 0 ≤ 2} := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    change -2 ≤ coeffVector 1 u 0 ∧ coeffVector 1 u 0 ≤ 2
    rw [coeffVector_one]
    have h := hu 0
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · intro hx
    change -2 ≤ x 0 ∧ x 0 ≤ 2 at hx
    refine ⟨fun _ => -x 0, fun _ => ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
    funext i
    fin_cases i
    simp [coeffVector_one]

private theorem continuous_prod_coeff {n : ℕ} (s : Finset (Fin n)) (k : ℕ) :
    Continuous (fun u : Fin n → ℝ => (∏ i ∈ s, (X^2 - C (u i) * X + 1 : ℝ[X])).coeff k) := by
  induction s using Finset.induction_on generalizing k with
  | empty => simpa only [Finset.prod_empty] using (continuous_const (y := (1 : ℝ[X]).coeff k))
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi, mul_comm (X^2 - _ + 1), coeff_quad]
    split_ifs <;> fun_prop (disch := assumption)

theorem body_compact (n : ℕ) : IsCompact (body n) :=
  (isCompact_pi_infinite (fun _ : Fin n => isCompact_Icc)).image
    (continuous_pi fun _ => continuous_prod_coeff _ _)

end OMA.S_mo_302352
