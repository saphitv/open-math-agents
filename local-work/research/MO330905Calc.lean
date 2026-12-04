import Mathlib

/-!
# Ehud Meir's double contour integral

Source: https://mathoverflow.net/questions/330905
Credit: @saphitv

We formalize the explicit integral in the question's edit. Both circles
are positively oriented, centered at zero, and have radius 0.99.
-/

namespace OMA.S_mo_330905

noncomputable def integrand (a b x : ℂ) : ℂ :=
  ((a⁻¹ - 1) * (b⁻¹ - 1)) /
    ((1 - a*b*x) * (1 - a*b⁻¹*x) * (1 - a⁻¹*b*x) * (1 - a⁻¹*b⁻¹*x) *
      (1 - a*x)^2 * (1 - a⁻¹*x)^2 * (1 - b*x)^2 * (1 - b⁻¹*x)^2)

noncomputable def doubleIntegral (x : ℂ) : ℂ :=
  ∮ b in C(0, (99 / 100 : ℝ)), ∮ a in C(0, (99 / 100 : ℝ)), integrand a b x

open Complex Real Metric Set
private noncomputable abbrev r : ℝ := 99 / 100
private noncomputable abbrev tau : ℂ := 2 * (Real.pi : ℂ) * Complex.I

private theorem weighted (R : ℝ) (hR : R ≠ 0) (G : ℂ → ℂ) :
    (∮ z in C(0,R), z⁻¹ * G z) =
      ∫ θ : ℝ in 0..2*Real.pi, I * G (circleMap 0 R θ) := by
  unfold circleIntegral
  apply intervalIntegral.integral_congr
  intro θ _
  have h : circleMap 0 R θ ≠ 0 := circleMap_ne_center hR
  dsimp only
  rw [deriv_circleMap, smul_eq_mul]
  field_simp

private theorem invert_weight (G : ℂ → ℂ) :
    (∮ z in C(0,r), z⁻¹ * G z⁻¹) = ∮ z in C(0,r⁻¹), z⁻¹ * G z := by
  rw [weighted r (by norm_num [r]) (fun z => G z⁻¹), weighted r⁻¹ (by norm_num [r]) G]
  simp only [circleMap_zero_inv]
  let f := fun θ => I * G (circleMap 0 r⁻¹ θ)
  change (∫ θ : ℝ in 0..2*Real.pi, f (-θ)) = ∫ θ : ℝ in 0..2*Real.pi, f θ
  rw [intervalIntegral.integral_comp_neg f]
  have hp : Function.Periodic f (2*Real.pi) :=
    fun θ => congrArg (fun w => I * G w) (periodic_circleMap 0 r⁻¹ θ)
  simpa using hp.intervalIntegral_add_eq (-(2*Real.pi)) 0

/-- A disk-holomorphic function and its inverted copy give an explicit contour integral. -/
private theorem split_integral {F G : ℂ → ℂ}
    (hG : ∀ z : ℂ, ‖z‖ ≤ 2 → DifferentiableAt ℂ G z)
    (hF : ∀ z : ℂ, ‖z‖ = r → F z = G z - z⁻¹ * G z⁻¹) :
    (∮ z in C(0,r), F z) = -tau * G 0 := by
  have hs (t : ℝ) (ht : t ≤ 2) : DifferentiableOn ℂ G (closedBall 0 t) := by
    intro z hz
    exact (hG z ((by simpa using hz : ‖z‖ ≤ t).trans ht)).differentiableWithinAt
  have cont : ContinuousOn G (sphere 0 r) :=
    (hs r (by norm_num [r])).continuousOn.mono sphere_subset_closedBall
  have cont' : ContinuousOn (fun z : ℂ => z⁻¹ * G z⁻¹) (sphere 0 r) := by
    intro z hz
    have hn : ‖z‖ = r := by simpa using hz
    have hne : z ≠ 0 := by intro h; norm_num [h,r] at hn
    exact ((continuousAt_inv₀ hne).mul ((hG z⁻¹ (by rw [norm_inv, hn]; norm_num [r])).continuousAt.comp
      (continuousAt_inv₀ hne))).continuousWithinAt
  rw [circleIntegral.integral_congr (by norm_num [r] : 0 ≤ r)
    (fun z hz => hF z (by simpa using hz))]
  rw [circleIntegral.integral_sub (cont.circleIntegrable (by norm_num [r]))
    (cont'.circleIntegrable (by norm_num [r])), invert_weight]
  have h0 := ((hs r (by norm_num [r])).mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero
    (by norm_num [r] : 0 ≤ r)
  have h1 := (hs r⁻¹ (by norm_num [r])).circleIntegral_sub_inv_smul (w := 0)
    (mem_ball_self (by norm_num [r] : 0 < r⁻¹))
  simpa [h0, tau, sub_zero, smul_eq_mul] using congrArg (fun c : ℂ => (∮ z in C(0,r), G z) - c) h1

private theorem recip_split {m : ℕ} {z n d o i p op pp pr : ℂ}
    (hz : z ≠ 0) (hd : d ≠ 0) (ho : o ≠ 0) (hop : op ≠ 0)
    (hi : i = z^(m+1)*op) (hr : pr = z^m*pp)
    (h : n*d = p*i - pr*o) :
    n/(i*o) = p/(d*o) - z⁻¹*(pp/(d*op)) := by
  have hni : i ≠ 0 := hi ▸ mul_ne_zero (pow_ne_zero _ hz) hop
  calc
    n/(i*o) = p/(d*o) - pr/(d*i) := by
      field_simp
      linear_combination h
    _ = _ := by
      rw [hi, hr, pow_succ]
      field_simp

private theorem away {a b : ℂ} (h : ‖b‖ < ‖a‖) : a - b ≠ 0 :=
  sub_ne_zero.mpr (fun he => (ne_of_gt h) (congrArg norm he))

private theorem small_one {a : ℂ} (h : ‖a‖ < 1) : 1 - a ≠ 0 :=
  away (by simpa using h)

private theorem small_add {a : ℂ} (h : ‖a‖ < 1) : 1 + a ≠ 0 := by
  simpa using small_one (a := -a) (by simpa using h)

noncomputable section
private def mid (b x : ℂ) := b^2*x^3 + b*x^6 + b*x^4 + 2*b*x^3 + b*x^2 + b + x^3
private def iC0 (b x : ℂ) : ℂ := b * mid b x
private def iC1 (b x : ℂ) : ℂ := -x^2*(b^4*x^2 + b^3*x^5 + 2*b^3*x^2 - 2*b^3 + 2*b^2*x^5 + 4*b^2*x^2 - 2*b^2 + b*x^5 + 2*b*x^2 - 2*b + x^2)
private def iC2 (b x : ℂ) : ℂ := x^3*(-b^4*x^3 + 2*b^3*x^5 - 2*b^3*x^3 - b^3 + 2*b^2*x^5 - 4*b^2*x^3 - 2*b^2 + 2*b*x^5 - 2*b*x^3 - b - x^3)
private def iC3 (b x : ℂ) : ℂ := b*x^4*(b^2*x^3 + b*x^6 + b*x^4 + 2*b*x^3 + b*x^2 + b + x^3)
private def iP (b x z : ℂ) := iC0 b x * z^0 + iC1 b x * z^1 + iC2 b x * z^2 + iC3 b x * z^3
private def iV (b x z : ℂ) := iC3 b x * z^0 + iC2 b x * z^1 + iC1 b x * z^2 + iC0 b x * z^3
private def eC0 (x : ℂ) : ℂ := -x^10 + x^8 + x^7 - 2*x^6 - 2*x^5 - 2*x^4 + x^3 + x^2 - 1
private def eC1 (x : ℂ) : ℂ := x^2*(x - 1)*(2*x^9 + 3*x^8 + x^7 - 3*x^6 - x^5 + 3*x^4 + 8*x^3 + 6*x^2 + 2*x - 1)
private def eC2 (x : ℂ) : ℂ := -x^3*(x + 1)*(x^4 + x^3 - 2*x^2 + x + 1)*(x^6 - x^4 - 2*x^3 - x^2 + 1)
private def eC3 (x : ℂ) : ℂ := x^5*(x - 1)*(x^9 - 2*x^8 - 6*x^7 - 8*x^6 - 3*x^5 + x^4 + 3*x^3 - x^2 - 3*x - 2)
private def eC4 (x : ℂ) : ℂ := -x^7*(x^10 - x^8 - x^7 + 2*x^6 + 2*x^5 + 2*x^4 - x^3 - x^2 + 1)
private def eP (x z : ℂ) := eC0 x * z^0 + eC1 x * z^1 + eC2 x * z^2 + eC3 x * z^3 + eC4 x * z^4
private def eV (x z : ℂ) := eC4 x * z^0 + eC3 x * z^1 + eC2 x * z^2 + eC1 x * z^3 + eC0 x * z^4
private def iO (b x z : ℂ) := (1-b*(x*z))*(b-x*z)*(1-x*z)^2
private def iI (b x z : ℂ) := (z-b*x)*(b*z-x)*(z-x)^2
private def iD (b x : ℂ) := (b-x^2)^2*(b+x)*(x-1)*(x+1)^3*(1+b*x)*(1-b*x^2)^2
private def iN (z : ℂ) := z^3*(1-z)
private def iK (b x : ℂ) := b^3*(1-b)/((1-b*x)^2*(b-x)^2)
private def eO (x z : ℂ) := (1-x*z)^2*(1+x*z)*(1-x^2*z)^2
private def eI (x z : ℂ) := (z-x)^2*(z+x)*(z-x^2)^2
private def eD (x : ℂ) := (x-1)^5*(x+1)^3*(x^2+1)^2*(x^2+x+1)^3
private def eN (x z : ℂ) := z^3*(z-1)*mid z x
private def eK (x : ℂ) := 1/((x-1)*(x+1)^3)
set_option maxHeartbeats 6000000 in
private theorem iIdentity (b x z : ℂ) :
    iN z * iD b x = iP b x z * iI b x z - iV b x z * iO b x z := by
  unfold iN iD iP iI iV iO iC0 iC1 iC2 iC3 mid
  ring
private theorem iInvO (b x z : ℂ) (hz : z ≠ 0) :
    iI b x z = z^4 * iO b x z⁻¹ := by
  unfold iI iO
  field_simp
private theorem iInvP (b x z : ℂ) (hz : z ≠ 0) :
    iV b x z = z^3 * iP b x z⁻¹ := by
  unfold iV iP
  field_simp
  ring
set_option maxHeartbeats 6000000 in
private theorem eIdentity (x z : ℂ) :
    eN x z * eD x = eP x z * eI x z - eV x z * eO x z := by
  unfold eN eD eP eI eV eO eC0 eC1 eC2 eC3 eC4 mid
  ring
private theorem eInvO (x z : ℂ) (hz : z ≠ 0) :
    eI x z = z^5 * eO x z⁻¹ := by
  unfold eI eO
  field_simp
private theorem eInvP (x z : ℂ) (hz : z ≠ 0) :
    eV x z = z^4 * eP x z⁻¹ := by
  unfold eV eP
  field_simp
  ring

private theorem tiny_mul {x z : ℂ} (hx : ‖x‖ < 1/10) (hz : ‖z‖ ≤ 2) : ‖x*z‖ < 1/4 := by
  rw [norm_mul]
  calc
    _ ≤ (1/10 : ℝ)*2 := mul_le_mul hx.le hz (norm_nonneg _) (by norm_num)
    _ < _ := by norm_num

private theorem tiny_sq {x : ℂ} (hx : ‖x‖ < 1/10) : ‖x^2‖ < 1/10 := by
  rw [norm_pow]
  calc
    _ ≤ (1/10 : ℝ)^2 := by gcongr
    _ < _ := by norm_num

private theorem x_factors {x : ℂ} (hx : ‖x‖ < 1/10) :
    x-1 ≠ 0 ∧ x+1 ≠ 0 ∧ x^2+1 ≠ 0 ∧ x^2+x+1 ≠ 0 := by
  have hh := tiny_sq hx
  refine ⟨fun h => (small_one (by linarith : ‖x‖ < 1)) (by linear_combination -h), ?_, ?_, ?_⟩
  · rw [add_comm x 1]; exact small_add (a := x) (by linarith)
  · rw [add_comm (x^2) 1]; exact small_add (a := x^2) (by linarith)
  · have he := norm_add_le (x^2) x
    rw [add_comm (x^2+x) 1]; exact small_add (a := x^2+x) (by linarith)

private theorem iO_ne {b x z : ℂ} (hb : ‖b‖ = r) (hx : ‖x‖ < 1/10) (hz : ‖z‖ ≤ 2) :
    iO b x z ≠ 0 := by
  have h := tiny_mul hx hz
  exact mul_ne_zero (mul_ne_zero (small_one (by rw [norm_mul,hb]; dsimp [r]; linarith))
    (away (by rw [hb]; dsimp [r]; linarith))) (pow_ne_zero _ (small_one (by linarith)))

private theorem eO_ne {x z : ℂ} (hx : ‖x‖ < 1/10) (hz : ‖z‖ ≤ 2) : eO x z ≠ 0 := by
  have h := tiny_mul hx hz
  have hs := tiny_mul (tiny_sq hx) hz
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (small_one (by linarith)))
    (small_add (by linarith))) (pow_ne_zero _ (small_one (by linarith)))

private theorem iD_ne {b x : ℂ} (hb : ‖b‖ = r) (hx : ‖x‖ < 1/10) : iD b x ≠ 0 := by
  have hs := tiny_sq hx
  obtain ⟨h1,h2,_,_⟩ := x_factors hx
  have ha : b+x ≠ 0 := by
    simpa using away (a := b) (b := -x) (by rw [norm_neg,hb]; dsimp [r]; linarith)
  have he : b-x^2 ≠ 0 := away (by rw [hb]; dsimp [r]; linarith)
  have hf := small_add (a := b*x) (by rw [norm_mul,hb]; dsimp [r]; linarith)
  have hg := small_one (a := b*x^2) (by rw [norm_mul,hb]; dsimp [r]; linarith)
  simp [iD, he, ha, h1, h2, hf, hg]

private theorem eD_ne {x : ℂ} (hx : ‖x‖ < 1/10) : eD x ≠ 0 := by
  obtain ⟨h1,h2,h3,h4⟩ := x_factors hx
  simp [eD,h1,h2,h3,h4]

private theorem scaled_ratio {u v a b k : ℂ} (hk : k ≠ 0) (ha : u*k = a) (hb : v*k = b) :
    u/v = a/b := by rw [← ha, ← hb, mul_div_mul_right _ _ hk]

private theorem clear_integrand {a b : ℂ} (x : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    integrand a b x = iK b x * (iN a/(iI b x a*iO b x a)) := by
  unfold integrand iK
  rw [div_mul_div_comm]
  apply scaled_ratio (k := a^4*b^4) (by positivity)
  · unfold iN
    field_simp
  · unfold iI iO
    field_simp

private def iH (b x z : ℂ) := iK b x * (iP b x z / (iD b x*iO b x z))
private def eH (x z : ℂ) := eK x * (eP x z / (eD x*eO x z))
private def outerFn (x b : ℂ) := eK x * (eN x b/(eI x b*eO x b))

private theorem iH_diff {b x z : ℂ} (hb : ‖b‖ = r) (hx : ‖x‖ < 1/10) (hz : ‖z‖ ≤ 2) :
    DifferentiableAt ℂ (iH b x) z := by
  unfold iH
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.div
  · unfold iP; fun_prop
  · unfold iO; fun_prop
  · exact mul_ne_zero (iD_ne hb hx) (iO_ne hb hx hz)

private theorem eH_diff {x z : ℂ} (hx : ‖x‖ < 1/10) (hz : ‖z‖ ≤ 2) :
    DifferentiableAt ℂ (eH x) z := by
  unfold eH
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.div
  · unfold eP; fun_prop
  · unfold eO; fun_prop
  · exact mul_ne_zero (eD_ne hx) (eO_ne hx hz)

private theorem circle_bounds {z : ℂ} (hz : ‖z‖ = r) : z ≠ 0 ∧ ‖z‖ ≤ 2 ∧ ‖z⁻¹‖ ≤ 2 := by
  refine ⟨fun hh => ?_, by rw [hz]; norm_num [r], by rw [norm_inv,hz]; norm_num [r]⟩
  norm_num [hh,r] at hz

private theorem inner_integral {b x : ℂ} (hb : ‖b‖ = r) (hx : ‖x‖ < 1/10) :
    (∮ a in C(0,r), integrand a b x) = -tau * iH b x 0 := by
  apply split_integral (fun _ hz => iH_diff hb hx hz)
  intro a ha
  obtain ⟨ha0, hle, hinv⟩ := circle_bounds ha
  rw [clear_integrand x ha0 (circle_bounds hb).1]
  rw [recip_split (m := 3) ha0 (iD_ne hb hx) (iO_ne hb hx hle) (iO_ne hb hx hinv)
    (iInvO b x a ha0) (iInvP b x a ha0) (iIdentity b x a)]
  unfold iH
  ring

private theorem outer_integral {x : ℂ} (hx : ‖x‖ < 1/10) :
    (∮ b in C(0,r), outerFn x b) = -tau * eH x 0 := by
  apply split_integral (fun _ hz => eH_diff hx hz)
  intro b hb
  obtain ⟨hb0, hle, hinv⟩ := circle_bounds hb
  unfold outerFn
  rw [recip_split (m := 4) hb0 (eD_ne hx) (eO_ne hx hle) (eO_ne hx hinv)
    (eInvO x b hb0) (eInvP x b hb0) (eIdentity x b)]
  unfold eH
  ring

private theorem inner_constant {b : ℂ} (hb : b ≠ 0) (x : ℂ) :
    -iH b x 0 = outerFn x b := by
  have hh : iP b x 0 = b * mid b x := by simp [iP, iC0]
  have ho : iO b x 0 = b := by simp [iO]
  unfold iH
  rw [hh,ho, mul_comm b (mid b x), mul_div_mul_right _ _ hb]
  unfold iK iD outerFn eK eN eI eO
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
  ring

private def numerator {A : Type*} [CommRing A] (z : A) :=
  z^10 - z^8 - z^7 + 2*z^6 + 2*z^5 + 2*z^4 - z^3 - z^2 + 1

private def denominator {A : Type*} [CommRing A] (z : A) :=
  (z-1)^6 * (z+1)^6 * (z^2+1)^2 * (z^2+z+1)^3

private theorem outer_constant (x : ℂ) : -eH x 0 = numerator x / denominator x := by
  have hh : eP x 0 = -numerator x := by simp [eP,eC0,numerator]; ring
  have ho : eO x 0 = 1 := by simp [eO]
  unfold eH
  rw [hh,ho,mul_one]
  unfold eK
  rw [div_mul_div_comm, one_mul, neg_div, neg_neg]
  congr 1
  unfold eD denominator
  ring

theorem explicit_integral {x : ℂ} (hx : ‖x‖ < 1/10) :
    doubleIntegral x = tau^2 * numerator x / denominator x := by
  unfold doubleIntegral
  calc
    _ = ∮ b in C(0,r), tau * outerFn x b := by
      apply circleIntegral.integral_congr (by norm_num [r])
      intro b hb
      have hn : ‖b‖ = r := by simpa using hb
      change (∮ a in C(0,r), integrand a b x) = tau * outerFn x b
      rw [inner_integral hn hx, ← inner_constant (circle_bounds hn).1 x]
      ring
    _ = _ := by
      rw [circleIntegral.integral_const_mul, outer_integral hx, ← neg_mul_eq_neg_mul,
        ← mul_neg, outer_constant]
      ring

theorem rational_representation :
    ∃ P Q : Polynomial ℂ, ∀ x : ℂ, ‖x‖ < 1 / 10 →
      Q.eval x ≠ 0 ∧ doubleIntegral x = P.eval x / Q.eval x := by
  refine ⟨Polynomial.C (tau^2) * numerator Polynomial.X, denominator Polynomial.X, ?_⟩
  intro x hx
  obtain ⟨h1,h2,h3,h4⟩ := x_factors hx
  constructor
  · simp [denominator, h1, h2, h3, h4]
  · simpa [numerator, denominator] using explicit_integral hx

end
end OMA.S_mo_330905
#print axioms OMA.S_mo_330905.rational_representation
