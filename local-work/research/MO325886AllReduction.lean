import OMAStatements.S_mo_325886

/-! Finite sign symmetry, determinant factorization, and the parity split of Hucht's products. -/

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

theorem parity_products {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    ∃ L : ℝ,
      HasProd (fun k : ℕ => Real.sqrt (1-q^(4*k+2)) / (1-q^(2*(k+1)))^(1/4 : ℝ)) L ∧
      HasProd (fun k : ℕ => ((1-q^(2*(k+1)))^(((-1 : ℝ)^(k+1))/4))⁻¹) L := by
  let f (k : ℕ) := Real.log (1 - q^(2*(k+1)))
  have hp (m : ℕ) (hm : m ≠ 0) : 0 < 1-q^m := sub_pos.mpr (pow_lt_one₀ hq.le hq1 hm)
  have hs : Summable f := by
    have hgeom := (summable_geometric_of_lt_one hq.le hq1).comp_injective
      (show Function.Injective (fun k : ℕ => 2*(k+1)) by intro i j h; dsimp at h; omega)
    simpa [f, sub_eq_add_neg, Function.comp_def] using Real.summable_log_one_add_of_summable hgeom.neg
  obtain ⟨a, ha⟩ := hs.comp_injective (show Function.Injective (fun k : ℕ => 2*k) by
    intro i j h; dsimp at h; omega)
  obtain ⟨b, hb⟩ := hs.comp_injective (show Function.Injective (fun k : ℕ => 2*k+1) by
    intro i j h; dsimp at h; omega)
  have he : HasSum (fun k => f (2*k)) a := ha
  have ho : HasSum (fun k => f (2*k+1)) b := hb
  have hall : HasSum f (a+b) := he.even_add_odd ho
  refine ⟨Real.exp (a/4-b/4), ?_, ?_⟩
  · apply Real.hasProd_of_hasSum_log
    · intro k
      exact div_pos (Real.sqrt_pos.2 (hp _ (by omega))) (Real.rpow_pos_of_pos (hp _ (by omega)) _)
    · rw [show a/4-b/4 = (1/2)*a - (1/4)*(a+b) by ring]
      apply ((he.mul_left (1/2 : ℝ)).sub (hall.mul_left (1/4 : ℝ))).congr
      intro S
      apply Finset.sum_congr rfl
      intro k _
      dsimp only [f]
      rw [Real.log_div (Real.sqrt_pos.2 (hp (4*k+2) (by omega))).ne'
        (Real.rpow_pos_of_pos (hp (2*(k+1)) (by omega)) _).ne',
        Real.log_sqrt (hp _ (by omega)).le, Real.log_rpow (hp _ (by omega))]
      rw [show 4*k+2 = 2*(2*k+1) by omega]
      ring
  · apply Real.hasProd_of_hasSum_log
    · intro k
      exact inv_pos.2 (Real.rpow_pos_of_pos (hp _ (by omega)) _)
    · rw [show a/4-b/4 = (1/4)*a + (-1/4)*b by ring]
      apply HasSum.even_add_odd
      · apply (he.mul_left (1/4 : ℝ)).congr
        intro S
        apply Finset.sum_congr rfl
        intro k _
        dsimp only
        rw [Real.log_inv, Real.log_rpow (hp _ (by omega)), pow_succ, pow_mul]
        norm_num [f]
      · apply (ho.mul_left (-1/4 : ℝ)).congr
        intro S
        apply Finset.sum_congr rfl
        intro k _
        dsimp only
        rw [Real.log_inv, Real.log_rpow (hp _ (by omega)),
          show (-1 : ℝ)^(2*k+1+1) = 1 by rw [show 2*k+1+1 = 2*(k+1) by omega, pow_mul]; norm_num]
        norm_num [f]

end HuchtFinite
namespace OMA.R_mo_325886_R1

open Filter Matrix OMA.S_mo_325886 HuchtFinite

/-- The Gram determinant evaluation for positive nome. -/
def H1 : Prop := ∀ q : ℝ, 0 < q → q < 1 → ∃ L : ℝ,
  HasProd (fun k : ℕ => ((1 - q^(2*(k+1)))^(1/4 : ℝ))⁻¹) L ∧
  Tendsto (fun M => (1 + (X M q)ᵀ * X M q).det) atTop (nhds L)

/-- One signed determinant, evaluated at a nome of either sign. -/
def H2 : Prop := ∀ u : ℝ, 0 < |u| → |u| < 1 → ∃ L : ℝ,
  HasProd (fun k : ℕ => Real.sqrt (1-u^(2*k+1)) / (1-u^(2*(k+1)))^(1/8 : ℝ)) L ∧
  Tendsto (fun M => (1 + X M u).det) atTop (nhds L)

theorem main : H1 → H2 → type_of% @OMA.S_mo_325886.main := by
  intro h1 h2 q hq hq1
  obtain ⟨a, hpa, hda⟩ := h2 q (by simpa [abs_of_pos hq]) (by simpa [abs_of_pos hq])
  obtain ⟨b, hpb, hdb⟩ := h2 (-q) (by simpa [abs_of_pos hq]) (by simpa [abs_of_pos hq])
  have odd_pow (k : ℕ) : (-q)^(2*k+1) = -(q^(2*k+1)) := (odd_two_mul_add_one k).neg_pow q
  have even_pow (k : ℕ) : (-q)^(2*(k+1)) = q^(2*(k+1)) := (even_two_mul _).neg_pow q
  simp only [odd_pow, even_pow, sub_neg_eq_add] at hpb
  have hsign (M : ℕ) : (1 - X M q).det = (1 + X M (-q)).det := by
    simpa [sub_eq_add_neg] using signed_det M q (-1)
  have hminus : Tendsto (fun M => (1 - X M q).det) atTop (nhds b) := by
    simpa only [hsign] using hdb
  refine ⟨h1 q hq hq1, ?_, ?_⟩
  · rintro s (rfl | rfl)
    · refine ⟨a, by simpa using hpa, by simpa using hda, ?_⟩
      have hs (M : ℕ) : (1 - X M (-q)).det = (1 + X M q).det := by
        simpa using (signed_det M q 1).symm
      simpa only [one_smul, hs] using hda
    · exact ⟨b, by simpa using hpb, by simpa [sub_eq_add_neg] using hminus,
        by simpa using hdb⟩
  · obtain ⟨v, hv, halt⟩ := parity_products hq hq1
    have hp := square_product hq hq1 hpa hpb
    exact ⟨a*b, hp, hp.unique hv ▸ halt, square_limit hda hminus⟩

end OMA.R_mo_325886_R1
