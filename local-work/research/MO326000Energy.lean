import Mathlib

namespace OMA.S_mo_326000

open Polynomial

lemma ode_energy (p : Polynomial ℝ) (d «λr» : ℝ) (hd : 1 ≤ d) (hl : 0 < «λr»)
    (hp : p.eval 0 = 1)
    (hode : ∀ x : ℝ, (1-x^2)*(p.derivative.derivative.eval x) -
      d*x*(p.derivative.eval x) + «λr»*p.eval x = 0) (x : ℝ) :
    1 ≤ (p.eval x)^2 + (1-x^2)*(p.derivative.eval x)^2/«λr» := by
  let E (t : ℝ) := (p.eval t)^2 + (1-t^2)*(p.derivative.eval t)^2/«λr»
  have hE (t : ℝ) : HasDerivAt E (2*(d-1)*t*(p.derivative.eval t)^2/«λr») t := by
    have h := ((p.hasDerivAt t).pow 2).add
      ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).pow 2)).mul
        ((p.derivative.hasDerivAt t).pow 2)).div_const «λr»)
    convert h using 1 <;> try rfl
    norm_num [Pi.pow_apply, Pi.sub_apply]
    field_simp [hl.ne']
    linear_combination -(p.derivative.eval t) * hode t
  have hdiff : Differentiable ℝ E := fun t => (hE t).differentiableAt
  have h0 : 1 ≤ E 0 := by
    simp only [E, hp, one_pow, zero_pow (by decide : 2 ≠ 0), sub_zero, one_mul]
    exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hl.le)
  apply h0.trans
  rcases le_total 0 x with hx | hx
  · have hm : MonotoneOn E (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _) hdiff.continuous.continuousOn
        hdiff.differentiableOn
      intro t ht
      rw [(hE t).deriv]
      have ht' : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
      exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hd))
        ht') (sq_nonneg _)) hl.le
    exact hm (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr hx) hx
  · have hm : AntitoneOn E (Set.Iic 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic _) hdiff.continuous.continuousOn
        hdiff.differentiableOn
      intro t ht
      rw [(hE t).deriv]
      have ht' : t ≤ 0 := Set.mem_Iic.mp (interior_subset ht)
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (by norm_num) (sub_nonneg.mpr hd)) ht') (sq_nonneg _)) hl.le
    exact hm (Set.mem_Iic.mpr hx) (Set.mem_Iic.mpr (le_refl (0 : ℝ))) hx

end OMA.S_mo_326000
