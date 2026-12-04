import OMAStatements.S_mo_51680

namespace RegularCommutatorRange

open Metric

section Banach
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem closedRange (L : E →L[ℂ] F) :
    IsClosed (Set.range L) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ x, infDist x (L.ker : Set E) ≤ C * ‖L x‖ := by
  let _ : IsClosed (L.ker : Set E) := L.isClosed_ker
  let q := L.ker.liftQL L le_rfl
  have inj : Function.Injective q := by
    change Function.Injective (L.ker.liftQ L.toLinearMap le_rfl)
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.ker_liftQ]
    exact le_antisymm (Submodule.map_le_iff_le_comap.mpr (by simp)) bot_le
  have hr : Set.range q = Set.range L := by
    ext y
    constructor
    · rintro ⟨u,rfl⟩
      obtain ⟨x,rfl⟩ := L.ker.mkQ_surjective u
      exact ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨L.ker.mkQ x,rfl⟩
  rw [← hr, q.isClosed_range_iff_antilipschitz_of_injective inj]
  have normq (x : E) : ‖L.ker.mkQ x‖ = infDist x (L.ker : Set E) :=
    QuotientAddGroup.norm_mk (S := L.ker.toAddSubgroup) x
  constructor
  · rintro ⟨K,hK⟩
    refine ⟨(K:ℝ)+1, by positivity, fun x => ?_⟩
    have h := hK.le_mul_dist (L.ker.mkQ x) 0
    simp only [map_zero, dist_zero_right] at h
    rw [normq] at h
    change infDist x (L.ker : Set E) ≤ (K:ℝ)*‖L x‖ at h
    linarith [norm_nonneg (L x)]
  · rintro ⟨C,hC,h⟩
    refine ⟨⟨C,hC.le⟩, q.antilipschitz_of_bound (fun u => ?_)⟩
    obtain ⟨x,rfl⟩ := L.ker.mkQ_surjective u
    rw [normq]
    exact h x
theorem nonclosed_iff_small_images (L : E →L[ℂ] F) :
    ¬ IsClosed (Set.range L) ↔ ∀ ε : ℝ, 0 < ε →
      ∃ x : E, infDist x (L.ker : Set E) = 1 ∧ ‖L x‖ < ε := by
  rw [closedRange]
  constructor
  · intro fail ε hε
    have bad : ∃ x, ε⁻¹ * ‖L x‖ < infDist x (L.ker : Set E) := by
      by_contra! good
      exact fail ⟨ε⁻¹, inv_pos.mpr hε, good⟩
    obtain ⟨x,h⟩ := bad
    let d := infDist x (L.ker : Set E)
    change ε⁻¹ * ‖L x‖ < d at h
    have hd : 0 < d := (mul_nonneg (inv_pos.mpr hε).le (norm_nonneg _)).trans_lt h
    let c : ℂ := ((d⁻¹ : ℝ) : ℂ)
    have hc : ‖c‖ = d⁻¹ := by simp [c, Real.norm_eq_abs, abs_of_pos hd]
    refine ⟨c • x, ?_, ?_⟩
    · have normq (y : E) : ‖L.ker.mkQ y‖ = infDist y (L.ker : Set E) :=
        QuotientAddGroup.norm_mk (S := L.ker.toAddSubgroup) y
      rw [← normq, map_smul, norm_smul, hc, normq]
      exact inv_mul_cancel₀ hd.ne'
    · rw [map_smul, norm_smul, hc, inv_mul_lt_iff₀ hd]
      rwa [inv_mul_lt_iff₀ hε, mul_comm ε d] at h
  · intro small ⟨C,hC,bound⟩
    obtain ⟨x,hx,h⟩ := small C⁻¹ (inv_pos.mpr hC)
    have hb := bound x
    rw [hx] at hb
    have h' := mul_lt_mul_of_pos_left h hC
    rw [mul_inv_cancel₀ hC.ne'] at h'
    linarith

end Banach

section Regular

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
abbrev Op (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] := H →L[ℂ] H

variable (b : HilbertBasis G ℂ H) (L : G → Op H)
    (hL : ∀ g x, L g (b x) = b (g*x))

include b hL in
theorem regular_isometry (g : G) (x : H) : ‖L g x‖ = ‖x‖ := by
  let v := fun i : G => b (g*i)
  have hv : Orthonormal ℂ v := b.orthonormal.comp _ (Equiv.mulLeft g).injective
  have hs := hv.orthogonalFamily.hasSum_linearIsometry (b.repr x)
  have ht := (L g).hasSum (b.hasSum_repr x)
  simp only [map_smul, hL] at ht
  simp only [LinearIsometry.toSpanSingleton_apply] at hs
  have eqn := ht.unique hs
  rw [eqn, LinearIsometry.norm_map, LinearIsometryEquiv.norm_map]

include b hL in
theorem regular_bound (g : G) : ‖L g‖ ≤ 1 :=
  (L g).opNorm_le_bound zero_le_one (fun x => by rw [regular_isometry b L hL, one_mul])

variable {L}
omit [Group G] in
theorem defectBound (B : ∀ g, ‖L g‖ ≤ 1) (T : Op H) (g : G) :
    ‖L g*T - T*L g‖ ≤ 2*‖T‖ := by
  have h := norm_sub_le (L g*T) (T*L g)
  have h₁ := norm_mul_le (L g) T
  have h₂ := norm_mul_le T (L g)
  nlinarith [mul_le_mul_of_nonneg_right (B g) (norm_nonneg T)]

noncomputable def defect (B : ∀ g, ‖L g‖ ≤ 1) :
    Op H →L[ℂ] lp (fun _ : G => Op H) ⊤ := by
  let d : Op H →ₗ[ℂ] lp (fun _ : G => Op H) ⊤ :=
    { toFun := fun T => ⟨fun g => L g*T - T*L g, memℓp_infty ⟨2*‖T‖,
          by rintro _ ⟨g,rfl⟩; exact defectBound B T g⟩⟩
      map_add' := by intro T S; apply lp.ext; funext g
                     change L g*(T+S) - (T+S)*L g = _ + _
                     simp only [mul_add,add_mul]; abel
      map_smul' := by intro c T; apply lp.ext; funext g
                      change L g*(c • T) - (c • T)*L g = c • (L g*T - T*L g)
                      rw [mul_smul_comm,smul_mul_assoc,smul_sub] }
  exact d.mkContinuous 2 fun T => ciSup_le (fun g => defectBound B T g)

theorem closedRange_regular :
    let B := regular_bound b L hL
    IsClosed (Set.range (defect B)) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ T : Op H,
        infDist T {S : Op H | ∀ g, S*L g = L g*S} ≤ C*(⨆ g, ‖L g*T - T*L g‖) := by
  dsimp only
  let D := defect (regular_bound b L hL)
  have ker : (D.ker : Set (Op H)) = {S : Op H | ∀ g, S*L g = L g*S} := by
    ext S
    change D S = 0 ↔ _
    constructor
    · intro h g
      have eqn := congrArg (fun v : lp (fun _ : G => Op H) ⊤ => v g) h
      exact (sub_eq_zero.mp eqn).symm
    · intro h
      apply lp.ext
      funext g
      exact sub_eq_zero.mpr (h g).symm
  have eval (x : Op H) (g : G) : (D x : G → Op H) g = L g*x - x*L g := rfl
  simpa only [ker, lp.norm_eq_ciSup, eval] using closedRange D

include hL in
theorem root_norm_eq_adjoint (S : Op H) (hS : ∀ g, S * L g = L g * S) :
    ‖S (b 1)‖ = ‖(ContinuousLinearMap.adjoint S) (b 1)‖ := by
  let y := S (b 1)
  let z := (ContinuousLinearMap.adjoint S) (b 1)
  have coeff (g : G) : inner ℂ (b g) y = inner ℂ z (b g⁻¹) := by
    let U : H →ₗᵢ[ℂ] H := ⟨(L g).toLinearMap, regular_isometry b L hL g⟩
    have eqn := U.inner_map_map (b 1) (S (b g⁻¹))
    change inner ℂ (L g (b 1)) (L g (S (b g⁻¹))) = _ at eqn
    have h := DFunLike.congr_fun (hS g) (b g⁻¹)
    change S (L g (b g⁻¹)) = L g (S (b g⁻¹)) at h
    rw [← h, hL, hL, mul_one, mul_inv_cancel] at eqn
    exact eqn.trans (S.adjoint_inner_left _ _).symm
  have inn : inner ℂ y y = inner ℂ z z := calc
    _ = ∑' g, inner ℂ y (b g) * inner ℂ (b g) y := (b.tsum_inner_mul_inner y y).symm
    _ = ∑' g : G, inner ℂ z (b g⁻¹) * inner ℂ (b g⁻¹) z := by
      apply tsum_congr
      intro g
      have h := congrArg (starRingEnd ℂ) (coeff g)
      simp only [inner_conj_symm] at h
      rw [h, coeff g, mul_comm]
    _ = _ := ((Equiv.inv G).tsum_eq (fun g => inner ℂ z (b g) * inner ℂ (b g) z)).trans
      (b.tsum_inner_mul_inner z z)
  have h : ‖y‖^2 = ‖z‖^2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inn]
  change ‖y‖ = ‖z‖
  nlinarith [norm_nonneg y, norm_nonneg z]

include hL in
theorem distance_lower (T : Op H) :
    (‖T (b 1)‖ - ‖(ContinuousLinearMap.adjoint T) (b 1)‖) / 2 ≤
      infDist T {S : Op H | ∀ g, S * L g = L g * S} := by
  apply (Metric.le_infDist ⟨0, fun g => by simp⟩).mpr
  intro S hS
  have h := root_norm_eq_adjoint b hL S hS
  have bound (U : Op H) : ‖U (b 1)‖ ≤ ‖U‖ := by
    simpa only [b.orthonormal.norm_eq_one, mul_one] using U.le_opNorm (b 1)
  have h₁ := bound (T - S)
  have h₂ := bound (ContinuousLinearMap.adjoint (S-T))
  change ‖T (b 1) - S (b 1)‖ ≤ ‖T-S‖ at h₁
  rw [LinearIsometryEquiv.norm_map, map_sub, norm_sub_rev S T] at h₂
  change ‖(ContinuousLinearMap.adjoint S) (b 1) - (ContinuousLinearMap.adjoint T) (b 1)‖ ≤ ‖T-S‖ at h₂
  rw [dist_eq_norm]
  linarith [norm_sub_norm_le (T (b 1)) (S (b 1)),
    norm_sub_norm_le ((ContinuousLinearMap.adjoint S) (b 1)) ((ContinuousLinearMap.adjoint T) (b 1))]

include hL in
theorem obstruction (family : ∀ n : ℕ, ∃ T : Op H,
    (⨆ g, ‖L g*T - T*L g‖) ≤ 1 ∧
    n ≤ ‖T (b 1)‖ - ‖(ContinuousLinearMap.adjoint T) (b 1)‖) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ T : Op H,
      infDist T {S : Op H | ∀ g, S*L g = L g*S} ≤ C*(⨆ g, ‖L g*T - T*L g‖) := by
  rintro ⟨C,hC,bound⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (2*C)
  obtain ⟨T, defect_le, gap⟩ := family n
  have h := (distance_lower b hL T).trans (bound T)
  have ub := mul_le_mul_of_nonneg_left defect_le hC.le
  linarith

end Regular

open OMA.S_mo_51680 in
theorem exactTarget :
    (type_of% @OMA.S_mo_51680.main) ↔
      ∀ (G : Type) [Group G] [Countable G] (H : Type) [NormedAddCommGroup H]
        [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis G ℂ H)
        (L : G → Op H) (hL : ∀ g x, L g (b x) = b (g*x)), ¬ Amenable G →
          ¬ IsClosed (Set.range (defect (regular_bound b L hL))) := by
  constructor
  · intro h G _ _ H _ _ _ b L hL notAmenable closed
    exact notAmenable (h G H b L hL ((closedRange_regular b hL).mp closed))
  · intro h G _ _ H _ _ _ b L hL estimate
    by_contra hn
    exact h G H b L hL hn ((closedRange_regular b hL).mpr estimate)

end RegularCommutatorRange

#print axioms RegularCommutatorRange.closedRange_regular
#print axioms RegularCommutatorRange.distance_lower
#print axioms RegularCommutatorRange.nonclosed_iff_small_images
#print axioms RegularCommutatorRange.obstruction
#print axioms RegularCommutatorRange.exactTarget
