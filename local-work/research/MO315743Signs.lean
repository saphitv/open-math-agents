import Mathlib

namespace OMA.S_mo_315743

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

private def polarity (b : Bool) : ℝ := if b then 1 else -1

private def signPoint {d : ℕ} (s : Fin d → Bool) : Space d :=
  WithLp.toLp 2 (fun j => polarity (s j))

private theorem signPoint_norm {d : ℕ} (s : Fin d → Bool) :
    ‖signPoint s‖ = Real.sqrt d := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
  congr 1
  have each (j : Fin d) : (signPoint s j)^2 = 1 := by
    change (polarity (s j))^2 = 1
    cases s j <;> norm_num [polarity]
  simp [each]

private theorem sign_exp_sum {d : ℕ} (v : Space d) (l : ℝ) :
    (∑ s : Fin d → Bool, Real.exp (l * inner ℝ v (signPoint s))) ≤
      2^d * Real.exp (l^2 * ‖v‖^2 / 2) := by
  let f (j : Fin d) (b : Bool) := Real.exp (l * v j * polarity b)
  have hinner (s : Fin d → Bool) :
      Real.exp (l * inner ℝ v (signPoint s)) = ∏ j, f j (s j) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro j _
    apply congrArg Real.exp
    change l * (polarity (s j) * star (v j)) = l * v j * polarity (s j)
    rw [star_trivial]
    ring
  have hfactor : (∑ s : Fin d → Bool, ∏ j, f j (s j)) = ∏ j, ∑ b : Bool, f j b := by
    simpa only [Fintype.piFinset_univ] using (Finset.sum_prod_piFinset (Finset.univ : Finset Bool) f)
  have hrow (j : Fin d) : (∑ b : Bool, f j b) ≤ 2 * Real.exp ((l * v j)^2 / 2) := by
    have H := Real.cosh_le_exp_half_sq (l * v j)
    rw [Real.cosh_eq] at H
    simp [f, polarity]
    linarith
  simp_rw [hinner]
  rw [hfactor]
  calc
    _ ≤ ∏ j, 2 * Real.exp ((l * v j)^2 / 2) := by
      apply Finset.prod_le_prod _ (fun j _ => hrow j)
      intro j _
      exact Finset.sum_nonneg (fun b _ => (Real.exp_pos _).le)
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [EuclideanSpace.real_norm_sq_eq]
      congr 2
      simp only [mul_pow, ← Finset.sum_div, ← Finset.mul_sum]

theorem sign_obstruction {d m : ℕ} (v : Fin m → Space d) {R t : ℝ}
    (hR : 0 < R) (ht : 0 < t) (hv : ∀ i, ‖v i‖ ≤ R)
    (hc : ∀ x : Space d, ∃ i, t * ‖x‖ ≤ |inner ℝ (v i) x|) :
    Real.exp ((d : ℝ) * t^2 / (2*R^2)) ≤ 2*(m : ℝ) := by
  let a := t * Real.sqrt d
  let l := a / R^2
  let P := fun (i : Fin m) (s : Fin d → Bool) => inner ℝ (v i) (signPoint s)
  have hl : 0 ≤ l := by dsimp [l,a]; positivity
  have hcover (s : Fin d → Bool) : Real.exp (l*a) ≤
      ∑ i, (Real.exp (l * P i s) + Real.exp ((-l) * P i s)) := by
    obtain ⟨i, hi⟩ := hc (signPoint s)
    rw [signPoint_norm] at hi
    change a ≤ |P i s| at hi
    have h : Real.exp (l*a) ≤ Real.exp (l * |P i s|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi hl)
    apply h.trans
    apply le_trans _ (Finset.single_le_sum (f := fun i => Real.exp (l * P i s) + Real.exp ((-l) * P i s))
      (fun _ _ => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Finset.mem_univ i))
    rcases le_total 0 (P i s) with hpos | hneg
    · rw [abs_of_nonneg hpos]; linarith [Real.exp_pos ((-l) * P i s)]
    · rw [abs_of_nonpos hneg, mul_neg, neg_mul]; linarith [Real.exp_pos (l * P i s)]
  have hrow (i : Fin m) (u : ℝ) :
      (∑ s, Real.exp (u * P i s)) ≤ 2^d * Real.exp (u^2 * R^2 / 2) := by
    apply (sign_exp_sum (v i) u).trans
    gcongr
    exact hv i
  let B := (2:ℝ)^d * Real.exp (l^2 * R^2 / 2)
  have hboth (i : Fin m) : (∑ s, (Real.exp (l * P i s) + Real.exp ((-l) * P i s))) ≤ B+B := by
    rw [Finset.sum_add_distrib]
    apply add_le_add (hrow i l)
    simpa [B] using hrow i (-l)
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d → Bool))) (fun s _ => hcover s)
  rw [Finset.sum_comm] at H
  have H' := H.trans (Finset.sum_le_sum (fun i _ => hboth i))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, B] at H'
  have hcancel : Real.exp (l*a) ≤ 2*(m:ℝ) * Real.exp (l^2 * R^2 / 2) := by
    apply le_of_mul_le_mul_left (a := (2:ℝ)^d) _ (by positivity)
    linarith only [H']
  have hdiv := (div_le_iff₀ (Real.exp_pos (l^2 * R^2 / 2))).mpr hcancel
  rw [← Real.exp_sub] at hdiv
  have hs : a^2 = t^2 * (d:ℝ) := by
    simp [a, mul_pow, Real.sq_sqrt]
  have he : l*a - l^2*R^2/2 = a^2/(2*R^2) := by
    dsimp [l]
    field_simp
    ring
  rw [he, hs, mul_comm (t^2)] at hdiv
  exact hdiv

end OMA.S_mo_315743
#print axioms OMA.S_mo_315743.sign_obstruction
