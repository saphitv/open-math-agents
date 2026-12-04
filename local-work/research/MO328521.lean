import Mathlib

/-!
# Closed subspaces of the disk algebra invariant under differentiation

Source: https://mathoverflow.net/questions/328521
Credit: @saphitv

The author specifies closed subspaces with the inherited supremum norm.
We realize them inside continuous functions on the closed unit disk.
An invariant space consists of holomorphic functions on the open disk.
The models below are coordinate functions of finite constant-coefficient
systems. In Jordan coordinates these are spans of exponential polynomials.
-/

namespace OMA.S_mo_328521

abbrev Disk := Metric.closedBall (0 : ℂ) 1
abbrev DiskFn := C(Disk, ℂ)
abbrev Vec (n : ℕ) := Fin n → ℂ

/-- Only values in the open disk enter the derivative condition. -/
noncomputable def value (f : DiskFn) (z : ℂ) : ℂ :=
  by classical exact if h : z ∈ Metric.closedBall (0 : ℂ) 1 then f ⟨z,h⟩ else 0

def IsDerivative (f g : DiskFn) : Prop :=
  ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt (value f) (value g z) z

def Invariant (V : Submodule ℂ DiskFn) : Prop :=
  ∀ f ∈ V, ∃ g ∈ V, IsDerivative f g

/-- The coordinates of the solution of u' = A u with initial vector v. -/
noncomputable def coordinate {n : ℕ} (A : Vec n →L[ℂ] Vec n) (v : Vec n)
    (i : Fin n) : DiskFn where
  toFun z := (NormedSpace.exp ((z : ℂ) • A) v) i
  continuous_toFun := by
    have he : Continuous (fun z : ℂ => NormedSpace.exp (z • A)) :=
      continuous_iff_continuousAt.mpr fun z => (hasDerivAt_exp_smul_const A z).continuousAt
    exact (continuous_apply i).comp (((ContinuousLinearMap.apply ℂ (Vec n) v).continuous.comp he).comp
      continuous_subtype_val)

open Metric Set Filter
open scoped Topology

private theorem val_on (f : DiskFn) (z : Disk) : value f z = f z := by simp [value,z.property]

private theorem val_cont (f : DiskFn) : ContinuousOn (value f) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun z : Disk => value f z)
  simpa only [val_on] using f.continuous

private theorem ball_closure : closure (ball (0:ℂ) 1) = closedBall 0 1 :=
  closure_ball _ one_ne_zero

private theorem agree {f g : DiskFn} (h : EqOn (value f) (value g) (ball 0 1)) : f = g := by
  have hh := h.of_subset_closure (val_cont f) (val_cont g) ball_subset_closedBall (by rw [ball_closure])
  ext z
  simpa only [val_on] using hh z.property

private theorem individual {f g : DiskFn} (hd : IsDerivative f g) (x y : Disk) :
    ‖f x-f y‖ ≤ ‖g‖ * ‖(x:ℂ)-y‖ := by
  have hi : LipschitzOnWith ‖g‖₊ (value f) (ball 0 1) := by
    apply (convex_ball (0:ℂ) 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    · exact fun z hz => (hd z hz).hasDerivWithinAt
    · intro z hz
      change ‖value g z‖ ≤ ‖g‖
      rw [show value g z = g ⟨z,ball_subset_closedBall hz⟩ from val_on g ⟨z,ball_subset_closedBall hz⟩]
      exact g.norm_coe_le_norm _
  have hcl := hi.closure (ball_closure ▸ val_cont f)
  rw [ball_closure] at hcl
  simpa only [val_on, dist_eq_norm, coe_nnnorm] using
    (hcl.dist_le_mul (x := (x:ℂ)) (y := (y:ℂ)) x.property y.property)

private theorem samples {V : Submodule ℂ DiskFn} (hc : IsClosed (V : Set DiskFn))
    (hv : Invariant V) : ∃ s : Finset Disk, ∀ f : V, (∀ z ∈ s, (f : DiskFn) z = 0) → f = 0 := by
  let : CompleteSpace V := hc.completeSpace_coe
  let ev (z : Disk) : V →L[ℂ] ℂ := (ContinuousMap.evalCLM ℂ z).comp V.subtypeL
  let delta (p : Disk × Disk) : V →L[ℂ] ℂ := ((p.1 : ℂ)-p.2)⁻¹ • (ev p.1 - ev p.2)
  have pointbound (f : V) : ∃ C : ℝ, ∀ p, ‖delta p f‖ ≤ C := by
    obtain ⟨g,_,hg⟩ := hv f f.property
    refine ⟨‖g‖, ?_⟩
    rintro ⟨x,y⟩
    change ‖((x:ℂ)-y)⁻¹ * ((f : DiskFn) x - (f : DiskFn) y)‖ ≤ ‖g‖
    rw [norm_mul, norm_inv]
    by_cases he : (x:ℂ) = y
    · simp [he]
    have hp : 0 < ‖(x:ℂ)-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    rw [inv_mul_eq_div, div_le_iff₀ hp]
    exact individual hg x y
  obtain ⟨C,hC⟩ := banach_steinhaus pointbound
  let ε : ℝ := 1 / (2*(|C|+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun z : Disk => ball z ε)
    (fun _ => isOpen_ball) (fun z _ => mem_iUnion.mpr ⟨z,mem_ball_self hε⟩)
  refine ⟨s, ?_⟩
  intro f hf
  have hsbound (x : Disk) : ‖(f : DiskFn) x‖ ≤ ‖f‖ / 2 := by
    obtain ⟨y,hy,hyx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    by_cases he : x = y
    · rw [he,hf y hy,norm_zero]; positivity
    have hxy : (x:ℂ)-y ≠ 0 := sub_ne_zero.mpr (fun h => he (Subtype.ext h))
    have hh := (delta (x,y)).le_opNorm f
    have hle := hh.trans (mul_le_mul_of_nonneg_right (hC (x,y)) (norm_nonneg f))
    change ‖((x:ℂ)-y)⁻¹ * ((f:DiskFn) x - (f:DiskFn) y)‖ ≤ C*‖f‖ at hle
    rw [hf y hy,sub_zero,norm_mul,norm_inv,inv_mul_eq_div,div_le_iff₀ (norm_pos_iff.mpr hxy)] at hle
    have hdist : ‖(x:ℂ)-y‖ < ε := by simpa only [mem_ball,Subtype.dist_eq,dist_eq_norm] using hyx
    have hsmall : (|C|+1)*‖(x:ℂ)-y‖ ≤ 1/2 := by
      dsimp [ε] at hdist
      rw [lt_div_iff₀ (by positivity)] at hdist
      linarith
    calc
      _ ≤ _ := hle
      _ ≤ (|C|+1)*‖f‖*‖(x:ℂ)-y‖ := by gcongr; linarith [le_abs_self C]
      _ = ‖f‖*((|C|+1)*‖(x:ℂ)-y‖) := by ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hsmall (norm_nonneg f)]
  have hnorm := (ContinuousMap.norm_le (f := (f:DiskFn)) (by positivity : 0 ≤ ‖f‖/2)).mpr hsbound
  change ‖f‖ ≤ ‖f‖/2 at hnorm
  exact norm_eq_zero.mp (by linarith [norm_nonneg f])


private theorem dim_of_samples {V : Submodule ℂ DiskFn} {s : Finset Disk}
    (hs : ∀ f : V, (∀ z ∈ s, (f : DiskFn) z = 0) → f = 0) : FiniteDimensional ℂ V := by
  let L : V →ₗ[ℂ] (s → ℂ) := LinearMap.pi (fun z => ((ContinuousMap.evalCLM ℂ (z:Disk)).comp V.subtypeL).toLinearMap)
  apply FiniteDimensional.of_injective L
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  exact fun f h => hs f fun z hz => congrFun h ⟨z,hz⟩

private theorem val_add (f g : DiskFn) : value (f+g) = value f + value g := by
  funext z
  by_cases hz : z ∈ closedBall (0:ℂ) 1 <;> simp [value,hz]
private theorem val_smul (c : ℂ) (f : DiskFn) : value (c • f) = c • value f := by
  funext z
  by_cases hz : z ∈ closedBall (0:ℂ) 1 <;> simp [value,hz]

private theorem dadd {f g a b : DiskFn} (hf : IsDerivative f a) (hg : IsDerivative g b) :
    IsDerivative (f+g) (a+b) := by
  intro z hz
  simpa only [val_add, Pi.add_apply] using (hf z hz).add (hg z hz)
private theorem dsmul {f a : DiskFn} (hf : IsDerivative f a) (c : ℂ) :
    IsDerivative (c • f) (c • a) := by
  intro z hz
  rw [val_smul,val_smul]
  exact (hf z hz).const_mul c
private theorem dunique {f a b : DiskFn} (ha : IsDerivative f a) (hb : IsDerivative f b) : a = b :=
  agree (fun z hz => (ha z hz).unique (hb z hz))

private theorem boundedD {V : Submodule ℂ DiskFn} [FiniteDimensional ℂ V] (hv : Invariant V) :
    ∃ D : V →L[ℂ] V, ∀ f : V, IsDerivative f (D f) := by
  classical
  choose g hg hd using fun f : V => hv f f.property
  let L : V →ₗ[ℂ] V :=
    { toFun := fun f => ⟨g f, hg f⟩
      map_add' := fun f f' => Subtype.ext (dunique (hd (f+f')) (dadd (hd f) (hd f')))
      map_smul' := fun c f => Subtype.ext (dunique (hd (c • f)) (dsmul (hd f) c)) }
  exact ⟨L.toContinuousLinearMap, hd⟩

private theorem algebra_constant {V : Submodule ℂ DiskFn} {s : Finset Disk}
    (hs : ∀ f : V, (∀ z ∈ s, (f : DiskFn) z = 0) → f = 0)
    (hm : ∀ f ∈ V, ∀ g ∈ V, f*g ∈ V) {f : DiskFn} (hf : f ∈ V) :
    ∃ c : ℂ, ∀ z : Disk, f z = c := by
  classical
  let poly (t : Finset Disk) : DiskFn := f * ∏ y ∈ t, (f - ContinuousMap.const _ (f y))
  have hp (t : Finset Disk) : poly t ∈ V := by
    induction t using Finset.induction_on with
    | empty => simpa [poly] using hf
    | @insert y t hy ih =>
      have he : poly (insert y t) = poly t * f - f y • poly t := by
        ext z
        simp [poly,Finset.prod_insert hy,smul_eq_mul]
        ring
      rw [he]
      exact V.sub_mem (hm _ ih _ hf) (V.smul_mem _ ih)
  have hz : poly s = 0 := congrArg Subtype.val (hs ⟨_,hp s⟩ (by
    intro z hzs
    simp only [poly,ContinuousMap.mul_apply,ContinuousMap.coe_prod,Finset.prod_apply,
      ContinuousMap.sub_apply,ContinuousMap.const_apply]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hzs (sub_self _))))
  have hfin : (range f).Finite := by
    apply ((s.image f).finite_toSet.insert 0).subset
    rintro _ ⟨z,rfl⟩
    have hh := congrArg (fun k : DiskFn => k z) hz
    simp only [poly,ContinuousMap.mul_apply,ContinuousMap.coe_prod,Finset.prod_apply,
      ContinuousMap.sub_apply,ContinuousMap.const_apply,ContinuousMap.zero_apply,mul_eq_zero,
      Finset.prod_eq_zero_iff,sub_eq_zero] at hh
    rcases hh with h | ⟨y,hy,he⟩
    · exact Or.inl h
    · exact Or.inr (Finset.mem_image.mpr ⟨y,hy,he.symm⟩)
  have hconn : IsPreconnected (range f) := by
    have : PreconnectedSpace Disk := isPreconnected_iff_preconnectedSpace.mp (convex_closedBall (0:ℂ) 1).isPreconnected
    exact isPreconnected_range f.continuous
  let z0 : Disk := ⟨0, mem_closedBall_self zero_le_one⟩
  exact ⟨f z0, fun z => (hconn.isDiscrete_iff_subsingleton.mp hfin.isDiscrete) ⟨z,rfl⟩ ⟨z0,rfl⟩⟩

private noncomputable def orbit {n : ℕ} (A : Vec n →L[ℂ] Vec n) (v : Vec n) (z : ℂ) : Vec n :=
  by classical exact NormedSpace.exp (z • A) v

private theorem orbit_deriv {n : ℕ} (A : Vec n →L[ℂ] Vec n) (v : Vec n) (z : ℂ) :
    HasDerivAt (orbit A v) (A (orbit A v z)) z := by
  unfold orbit
  simpa only [mul_apply_eq_comp, map_zero, zero_add, add_zero] using
    (hasDerivAt_exp_smul_const' A z).clm_apply (hasDerivAt_const z v)

private theorem ode_unique {n : ℕ} (A : Vec n →L[ℂ] Vec n) (F : ℂ → Vec n)
    (h : ∀ z ∈ ball (0:ℂ) 1, HasDerivAt F (A (F z)) z) :
    EqOn F (orbit A (F 0)) (ball 0 1) := by
  let H (z : ℂ) := NormedSpace.exp (z • (-A)) (F z)
  have hH (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) : HasDerivAt H 0 z := by
    have hh := (hasDerivAt_exp_smul_const (-A) z).clm_apply (h z hz)
    simpa [H,mul_apply_eq_comp] using hh
  intro z hz
  have hb := (convex_ball (0:ℂ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => (hH w hw).hasDerivWithinAt) (fun _ _ => (by simp : ‖(0:Vec n)‖ ≤ 0))
    (mem_ball_self zero_lt_one) hz
  have he : H z = F 0 := by
    have := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hb : ‖H z-H 0‖ ≤ 0))
    simpa [H] using this
  let +nondep : NormedAlgebra ℚ (Vec n →L[ℂ] Vec n) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hm : NormedSpace.exp (z • A) * NormedSpace.exp (z • (-A)) = 1 := by
    rw [smul_neg, ← NormedSpace.exp_add_of_commute (Commute.refl (z • A)).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  calc
    F z = (NormedSpace.exp (z • A) * NormedSpace.exp (z • (-A))) (F z) := by rw [hm]; rfl
    _ = orbit A (F 0) z := congrArg (fun u : Vec n => (NormedSpace.exp (z • A) : Vec n →L[ℂ] Vec n) u) he

private theorem model_invariant {n : ℕ} (A : Vec n →L[ℂ] Vec n) (v : Vec n) :
    Invariant (Submodule.span ℂ (range (coordinate A v))) := by
  classical
  let W := Submodule.span ℂ (range (coordinate A v))
  have coeff (i : Fin n) (u : Vec n) : (A u) i = ∑ j, (A (Pi.single j 1)) i * u j := by
    have hh := congrArg (fun w : Vec n => A w i) ((Pi.basisFun ℂ (Fin n)).sum_repr u)
    simpa [map_sum,Pi.basisFun_apply,mul_comm] using hh.symm
  intro f hf
  induction hf using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    let k (j : Fin n) := A (Pi.single j 1) i
    let g : DiskFn := ∑ j, k j • coordinate A v j
    refine ⟨g, W.sum_mem (fun j _ => W.smul_mem _ (Submodule.subset_span ⟨j,rfl⟩)), ?_⟩
    intro z hz
    have hh := (ContinuousLinearMap.proj (R := ℂ) i : Vec n →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt z
      (orbit_deriv A v z)
    have he : (fun w => orbit A v w i) =ᶠ[𝓝 z] value (coordinate A v i) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      simp [value,ball_subset_closedBall hw, coordinate,orbit]
    have hg : value g z = A (orbit A v z) i := by
      rw [coeff]
      simp [value,ball_subset_closedBall hz,g,k,coordinate,orbit,smul_eq_mul]
    rw [hg]
    exact hh.congr_of_eventuallyEq he.symm
  | zero =>
    have hh : value 0 = fun _ => 0 := by funext z; simp [value]
    exact ⟨0,W.zero_mem,fun z _ => by rw [hh]; exact hasDerivAt_const z 0⟩
  | add a b _ _ ia ib =>
    obtain ⟨g,hg,dg⟩ := ia
    obtain ⟨u,hu,du⟩ := ib
    exact ⟨_, W.add_mem hg hu, dadd dg du⟩
  | smul c a _ ih =>
    obtain ⟨g,hg,dg⟩ := ih
    exact ⟨_, W.smul_mem c hg, dsmul dg c⟩


private theorem model_of_bounded {V : Submodule ℂ DiskFn} [FiniteDimensional ℂ V]
    (D : V →L[ℂ] V) (hD : ∀ f : V, IsDerivative f (D f)) :
    ∃ (n : ℕ) (A : Vec n →L[ℂ] Vec n) (v : Vec n),
      V = Submodule.span ℂ (range (coordinate A v)) := by
  classical
  let n := Module.finrank ℂ V
  let B : Module.Basis (Fin n) ℂ V := Module.finBasis ℂ V
  let m (i j : Fin n) : ℂ := B.repr (D (B i)) j
  let A : Vec n →L[ℂ] Vec n :=
    ContinuousLinearMap.pi (fun i => ∑ j, m i j • (ContinuousLinearMap.proj (R := ℂ) j : Vec n →L[ℂ] ℂ))
  let F (z : ℂ) : Vec n := fun i => value (B i) z
  have hF (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) : HasDerivAt F (A (F z)) z := by
    apply hasDerivAt_pi.mpr
    intro i
    let x : Disk := ⟨z,ball_subset_closedBall hz⟩
    let L := (ContinuousMap.evalCLM ℂ x).comp V.subtypeL
    have he := congrArg L (B.sum_repr (D (B i)))
    rw [map_sum] at he
    simp_rw [map_smul] at he
    have hx : A (F z) i = value (D (B i)) z := by
      change A (F (x:ℂ)) i = value (D (B i)) x
      simpa [A,F,m,L,sum_apply,val_on,smul_eq_mul] using he
    rw [hx]
    exact hD (B i) z hz
  have he := ode_unique A F hF
  have hi (i : Fin n) : (B i : DiskFn) = coordinate A (F 0) i := by
    apply agree
    intro z hz
    have hh := congrFun (he hz) i
    have hn : ‖z‖ ≤ 1 := by simpa using (ball_subset_closedBall hz : z ∈ closedBall (0:ℂ) 1)
    simpa [F,coordinate,orbit,value,hn,ball_subset_closedBall hz] using hh
  refine ⟨n,A,F 0,le_antisymm ?_ ?_⟩
  · intro f hf
    let u : V := ⟨f,hf⟩
    have heq : ∑ i, B.repr u i • (B i : DiskFn) = f := by
      have hh := congrArg V.subtype (B.sum_repr u)
      rw [map_sum] at hh
      simp_rw [map_smul] at hh
      exact hh
    rw [← heq]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (hi i ▸ Submodule.subset_span ⟨i,rfl⟩))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [← hi]
    exact (B i).property

theorem classification (V : Submodule ℂ DiskFn) (hc : IsClosed (V : Set DiskFn)) :
    (Invariant V ↔ ∃ (n : ℕ) (A : Vec n →L[ℂ] Vec n) (v : Vec n),
      V = Submodule.span ℂ (range (coordinate A v))) ∧
    (Invariant V → ∃ D : V →L[ℂ] V, ∀ f : V, IsDerivative f (D f)) ∧
    (Invariant V → (∀ f ∈ V, ∀ g ∈ V, f*g ∈ V) →
      ∀ f ∈ V, ∃ c : ℂ, ∀ z : Disk, f z = c) := by
  have bd (hv : Invariant V) : ∃ D : V →L[ℂ] V, ∀ f : V, IsDerivative f (D f) := by
    obtain ⟨s,hs⟩ := samples hc hv
    let := dim_of_samples hs
    exact boundedD hv
  refine ⟨⟨?_,?_⟩,bd,?_⟩
  · intro hv
    obtain ⟨s,hs⟩ := samples hc hv
    let := dim_of_samples hs
    obtain ⟨D,hD⟩ := bd hv
    exact model_of_bounded D hD
  · rintro ⟨n,A,v,rfl⟩
    exact model_invariant A v
  · intro hv hm f hf
    obtain ⟨s,hs⟩ := samples hc hv
    exact algebra_constant hs hm hf

end OMA.S_mo_328521
#print axioms OMA.S_mo_328521.classification
