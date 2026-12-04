import OMAStatements.S_mo_325886

/-! Finite determinant identities for Hucht's Cauchy-type matrix. -/

namespace HuchtFinite

open Matrix OMA.S_mo_325886

private def D (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  diagonal fun i => (-1 : ℝ)^i.val

private theorem D_mul_D (M : ℕ) : D M * D M = 1 := by
  rw [D, diagonal_mul_diagonal]
  rw [← (diagonal_one : diagonal (fun _ : Fin M => (1 : ℝ)) = 1)]
  apply congrArg diagonal
  funext i
  rw [← mul_pow]
  norm_num

theorem neg_nome (M : ℕ) (q : ℝ) : X M (-q) = -(D M * X M q * D M) := by
  ext i j
  simp only [D, mul_diagonal, diagonal_mul, Matrix.neg_apply, X]
  rw [show -q = (-1) * q by ring, mul_pow, pow_succ, pow_add]
  ring

theorem signed_det (M : ℕ) (q s : ℝ) :
    (1 + s • X M q).det = (1 - s • X M (-q)).det := by
  have h : 1 - s • X M (-q) = D M * (1 + s • X M q) * D M := by
    rw [neg_nome, smul_neg, sub_neg_eq_add, mul_add, mul_one, add_mul, D_mul_D,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [h, Matrix.det_mul_comm, ← Matrix.mul_assoc, D_mul_D, one_mul]

theorem det_square (M : ℕ) (q : ℝ) :
    (1 - (X M q)^2).det = (1 + X M q).det * (1 - X M q).det := by
  rw [← Matrix.det_mul]
  congr 1
  noncomm_ring

open Filter in
theorem square_limit {q a b : ℝ}
    (ha : Tendsto (fun M => (1 + X M q).det) atTop (nhds a))
    (hb : Tendsto (fun M => (1 - X M q).det) atTop (nhds b)) :
    Tendsto (fun M => (1 - (X M q)^2).det) atTop (nhds (a*b)) := by
  simpa only [det_square] using ha.mul hb

theorem signed_terms_mul {x y : ℝ} (hx : x < 1) (hy : 0 < 1-y) :
    (Real.sqrt (1-x) / (1-y)^(1/8 : ℝ)) * (Real.sqrt (1+x) / (1-y)^(1/8 : ℝ)) =
    Real.sqrt (1-x^2) / (1-y)^(1/4 : ℝ) := by
  rw [div_mul_div_comm, ← Real.sqrt_mul (by linarith : 0 ≤ 1-x), ← Real.rpow_add hy]
  ring_nf

theorem square_product {q a b : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (ha : HasProd (fun k : ℕ => Real.sqrt (1-q^(2*k+1)) / (1-q^(2*(k+1)))^(1/8 : ℝ)) a)
    (hb : HasProd (fun k : ℕ => Real.sqrt (1+q^(2*k+1)) / (1-q^(2*(k+1)))^(1/8 : ℝ)) b) :
    HasProd (fun k : ℕ => Real.sqrt (1-q^(4*k+2)) / (1-q^(2*(k+1)))^(1/4 : ℝ)) (a*b) := by
  convert ha.mul hb using 1
  funext k
  rw [signed_terms_mul (pow_lt_one₀ hq.le hq1 (by omega))
    (sub_pos.mpr (pow_lt_one₀ hq.le hq1 (by omega))), ← pow_mul]
  congr 4
  omega

end HuchtFinite

#print axioms HuchtFinite.signed_det
#print axioms HuchtFinite.square_limit
#print axioms HuchtFinite.square_product
