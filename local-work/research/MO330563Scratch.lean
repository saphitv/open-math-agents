import Mathlib

/-!
# Milnor numbers of the real and imaginary parts of a holomorphic germ

Source: https://mathoverflow.net/questions/330563
Credit: @saphitv

The Milnor number is the dimension of the local analytic algebra modulo its
Jacobian ideal. We use the usual finite Milnor number, and include finiteness
of both real algebras in the conclusion. The same space of n complex
coordinates supplies the 2n real coordinates after restriction of scalars.
-/

namespace OMA.S_mo_330563

open Filter
open scoped Topology

variable (𝕜 E : Type*) [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Scalars act on germs by constant functions. -/
noncomputable instance germAlgebra : Algebra 𝕜 (Germ (𝓝 (0 : E)) 𝕜) :=
  ((Germ.coeRingHom (𝓝 (0 : E))).comp (Pi.constRingHom E 𝕜)).toAlgebra

/-- The ring of germs analytic at the origin. -/
def localAnalytic : Subalgebra 𝕜 (Germ (𝓝 (0 : E)) 𝕜) where
  carrier := {g | ∃ u : E → 𝕜, AnalyticAt 𝕜 u 0 ∧ Germ.ofFun u = g}
  mul_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u * v, hu.mul hv, rfl⟩
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u + v, hu.add hv, rfl⟩
  algebraMap_mem' c := ⟨fun _ => c, analyticAt_const, rfl⟩
  one_mem' := ⟨fun _ => 1, analyticAt_const, rfl⟩
  zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩

/-- All constant directional derivatives generate the same ideal as the coordinate partials. -/
noncomputable def jacobian (f : E → 𝕜) : Ideal (localAnalytic 𝕜 E) :=
  Ideal.span {g | ∃ v : E, g.val = Germ.ofFun (fun x => fderiv 𝕜 f x v)}

abbrev milnorAlgebra (f : E → 𝕜) := (localAnalytic 𝕜 E) ⧸ jacobian 𝕜 E f

theorem main : ∀ (n : ℕ) (f : (Fin n → ℂ) → ℂ), AnalyticAt ℂ f 0 →
    FiniteDimensional ℂ (milnorAlgebra ℂ _ f) →
    FiniteDimensional ℝ (milnorAlgebra ℝ _ (Complex.re ∘ f)) ∧
    FiniteDimensional ℝ (milnorAlgebra ℝ _ (Complex.im ∘ f)) ∧
    Module.finrank ℝ (milnorAlgebra ℝ _ (Complex.re ∘ f)) =
      (Module.finrank ℂ (milnorAlgebra ℂ _ f)) ^ 2 ∧
    Module.finrank ℝ (milnorAlgebra ℝ _ (Complex.im ∘ f)) =
      (Module.finrank ℂ (milnorAlgebra ℂ _ f)) ^ 2 := by
  sorry

end OMA.S_mo_330563
open Filter
open scoped Topology

namespace OMA.S_mo_330563

private theorem component_derivatives {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x : E} (hf : DifferentiableAt ℂ f x) (v : E) :
    fderiv ℝ (Complex.re ∘ f) x v = (fderiv ℂ f x v).re ∧
    fderiv ℝ (Complex.im ∘ f) x v = (fderiv ℂ f x v).im := by
  have h := hf.hasFDerivAt.restrictScalars ℝ
  exact ⟨DFunLike.congr_fun (Complex.reCLM.hasFDerivAt.comp x h).fderiv v,
    DFunLike.congr_fun (Complex.imCLM.hasFDerivAt.comp x h).fderiv v⟩

/-- The two real components have identical Jacobian ideals as ideals of real analytic germs. -/
theorem real_imag_jacobian {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) :
    jacobian ℝ _ (Complex.re ∘ f) = jacobian ℝ _ (Complex.im ∘ f) := by
  unfold jacobian
  congr 1
  ext g
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨Complex.I • v, hv.trans (Germ.coe_eq.mpr ?_)⟩
    filter_upwards [hf.eventually_analyticAt] with x hx
    rw [(component_derivatives hx.differentiableAt v).1,
      (component_derivatives hx.differentiableAt (Complex.I • v)).2, map_smul]
    simp [smul_eq_mul, Complex.mul_im]
  · rintro ⟨v, hv⟩
    refine ⟨(-Complex.I) • v, hv.trans (Germ.coe_eq.mpr ?_)⟩
    filter_upwards [hf.eventually_analyticAt] with x hx
    rw [(component_derivatives hx.differentiableAt v).2,
      (component_derivatives hx.differentiableAt ((-Complex.I) • v)).1, map_smul]
    simp [smul_eq_mul, Complex.mul_re]

theorem real_imag_milnor_eq {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) :
    Module.finrank ℝ (milnorAlgebra ℝ _ (Complex.re ∘ f)) =
      Module.finrank ℝ (milnorAlgebra ℝ _ (Complex.im ∘ f)) := by
  unfold milnorAlgebra
  rw [real_imag_jacobian hf]

/-- A nonzero first partial at the origin makes the Jacobian ideal the entire germ ring. -/
theorem jacobian_eq_top_of_regular {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : E → 𝕜} (hf : AnalyticAt 𝕜 f 0)
    (v : E) (hv : fderiv 𝕜 f 0 v ≠ 0) : jacobian 𝕜 E f = ⊤ := by
  let d (x : E) := fderiv 𝕜 f x v
  have hd : AnalyticAt 𝕜 d 0 := ((ContinuousLinearMap.apply 𝕜 𝕜 v).analyticAt _).comp hf.fderiv
  let a : localAnalytic 𝕜 E := ⟨Germ.ofFun d, d, hd, rfl⟩
  let b : localAnalytic 𝕜 E := ⟨Germ.ofFun (fun x => (d x)⁻¹), _, hd.inv hv, rfl⟩
  have hb : b * a = 1 := by
    apply Subtype.ext
    change Germ.ofFun (fun x => (d x)⁻¹ * d x) = Germ.ofFun (l := 𝓝 0) (fun _ => 1)
    exact Germ.coe_eq.mpr ((hd.continuousAt.eventually_ne hv).mono fun x hx => inv_mul_cancel₀ hx)
  apply (Ideal.eq_top_iff_one _).mpr
  rw [← hb]
  exact (jacobian 𝕜 E f).mul_mem_left b (Ideal.subset_span ⟨v, rfl⟩)

open scoped TensorProduct

/-- Once the complexification is identified with the two Jacobian factors, their dimensions
give the square. The analytic identification is a separate hypothesis here. -/
theorem dimension_of_complexification {R A B : Type*} [AddCommGroup R] [Module ℝ R]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (h : (ℂ ⊗[ℝ] R) ≃ₗ[ℂ] (A ⊗[ℂ] B)) (hc : Module.finrank ℂ B = Module.finrank ℂ A) :
    Module.finrank ℝ R = (Module.finrank ℂ A)^2 := by
  simpa only [Module.finrank_baseChange, Module.finrank_tensorProduct, hc, pow_two] using h.finrank_eq

end OMA.S_mo_330563
#print axioms OMA.S_mo_330563.jacobian_eq_top_of_regular
#print axioms OMA.S_mo_330563.dimension_of_complexification
#print axioms OMA.S_mo_330563.real_imag_milnor_eq
