import Mathlib

/-!
# Cups in a bounded strictly convex domain

Source: https://mathoverflow.net/questions/327324
Credit: @saphitv

The author confirms boundedness in the comments. Surface measure is
(n−1)-dimensional Hausdorff measure. Strict convexity is imposed on the
closure so that a nontrivial boundary segment is excluded. The final clause
asks for a counterexample to the extension to arbitrary convex domains.
-/

namespace OMA.S_mo_327324

open Set Metric MeasureTheory

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A nonempty connected component left after an affine hyperplane is removed. -/
def IsCup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (D C : Set E) : Prop :=
  ∃ (l : E →L[ℝ] ℝ) (t : ℝ) (x : E), l ≠ 0 ∧ x ∈ closure D ∧ l x ≠ t ∧
    C = connectedComponentIn (closure D ∩ {y | l y ≠ t}) x

/-- Disjoint cups avoid the protected compact set and cover all but an arbitrarily
small amount of the boundary surface measure. -/
def CanPeel {n : ℕ} (D : Set (Space n)) : Prop :=
  ∀ (K : Set (Space n)), IsCompact K → K ⊆ D → ∀ ε : ℝ, 0 < ε →
    ∃ (m : ℕ) (C : Fin m → Set (Space n)),
      (∀ i, IsCup D (C i) ∧ Disjoint (C i) K) ∧ Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      Measure.hausdorffMeasure ((n : ℝ) - 1) (frontier D \ ⋃ i, C i) < ENNReal.ofReal ε

end OMA.S_mo_327324

namespace OMA.S_mo_327324

open Set Metric MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem component_pos {S : Set E} (hS : Convex ℝ S) (l : E →L[ℝ] ℝ)
    {t : ℝ} {x : E} (hx : x ∈ S) (hxt : t < l x) :
    connectedComponentIn (S ∩ {y | l y ≠ t}) x = S ∩ {y | t < l y} := by
  let U := S ∩ {y | l y ≠ t}
  have memx : x ∈ U := ⟨hx,hxt.ne'⟩
  apply le_antisymm
  · intro y hy
    have hyU := connectedComponentIn_subset U x hy
    refine ⟨hyU.1,?_⟩
    change t < l y
    by_contra! hle
    obtain ⟨p,hp,he⟩ := isPreconnected_connectedComponentIn.intermediate_value
      hy (mem_connectedComponentIn memx) l.continuous.continuousOn (show t ∈ Icc (l y) (l x) from ⟨hle,hxt.le⟩)
    exact (connectedComponentIn_subset U x hp).2 he
  · apply (hS.inter (convex_halfSpace_gt l.toLinearMap.isLinear _)).isPreconnected.subset_connectedComponentIn
      (show x ∈ S ∩ {y | t < l y} from ⟨hx,hxt⟩)
    exact fun _ hy => ⟨hy.1,hy.2.ne'⟩

/-- For a convex domain the connected components in the definition of a cup
are precisely the nonempty intersections with an open halfspace. -/
theorem isCup_iff_halfspace {D C : Set E} (hD : Convex ℝ D) :
    IsCup D C ↔ ∃ (l : E →L[ℝ] ℝ) (t : ℝ), l ≠ 0 ∧ C.Nonempty ∧
      C = closure D ∩ {y | t < l y} := by
  constructor
  · rintro ⟨l,t,x,hl,hx,hxt,rfl⟩
    have hn := connectedComponentIn_nonempty_iff.mpr
      (show x ∈ closure D ∩ {y | l y ≠ t} from ⟨hx,hxt⟩)
    rcases lt_or_gt_of_ne hxt with h | h
    · refine ⟨-l,-t,neg_ne_zero.mpr hl,hn,?_⟩
      have eq : {y | l y ≠ t} = {y | (-l) y ≠ -t} := by ext y; simp
      rw [eq]
      exact component_pos hD.closure (-l) hx (by simpa using h)
    · exact ⟨l,t,hl,hn,component_pos hD.closure l hx h⟩
  · rintro ⟨l,t,hl,⟨x,hx⟩,rfl⟩
    exact ⟨l,t,x,hl,hx.1,hx.2.ne', (component_pos hD.closure l hx.1 hx.2).symm⟩

end OMA.S_mo_327324
#print axioms OMA.S_mo_327324.isCup_iff_halfspace


namespace OctaCups
open Set MeasureTheory
open scoped ENNReal NNReal BigOperators

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Facet := Fin 3 → Bool
abbrev Vertex := Fin 3 × Bool
def sg : Bool → ℝ | true => 1 | false => -1
def weight (x : E) : ℝ := ∑ j, |x j|
def body : Set E := {x | weight x ≤ 1}
def core : Set E := {x | weight x ≤ 3/4}
def patch (b : Facet) : Set E := {x | weight x = 1 ∧ ∀ j, 1/4 < sg (b j) * x j}
noncomputable def vertex (v : Vertex) : E := sg v.2 • (EuclideanSpace.basisFun (Fin 3) ℝ v.1)
def cut (f : E →L[ℝ] ℝ) (t : ℝ) : Set E := {x | x ∈ body ∧ t < f x}

private theorem abs_sg (b : Bool) : |sg b| = 1 := by cases b <;> norm_num [sg]
private theorem sq_sg (b : Bool) : sg b * sg b = 1 := by cases b <;> norm_num [sg]

theorem vertex_mem_body (v : Vertex) : vertex v ∈ body := by
  change ∑ j, |(sg v.2 • (EuclideanSpace.basisFun (Fin 3) ℝ v.1)) j| ≤ 1
  simp [EuclideanSpace.basisFun_apply,EuclideanSpace.single, PiLp.single_apply,
    PiLp.smul_apply,apply_ite abs,abs_sg]

theorem cut_has_vertex (f : E →L[ℝ] ℝ) (t : ℝ) (h : (cut f t).Nonempty) :
    ∃ v, vertex v ∈ cut f t := by
  obtain ⟨x,hx,hfx⟩ := h
  by_contra! hn
  let B := EuclideanSpace.basisFun (Fin 3) ℝ
  have HB (j : Fin 3) : |f (B j)| ≤ t := by
    have hg (b : Bool) : f (vertex (j,b)) ≤ t :=
      le_of_not_gt fun hh => hn (j,b) ⟨vertex_mem_body _,hh⟩
    have hp := hg true
    have hm := hg false
    simp [vertex,sg] at hp hm
    rw [show B j = EuclideanSpace.single j 1 from EuclideanSpace.basisFun_apply ..]
    exact abs_le.mpr ⟨by linarith, hp⟩
  have ht : 0 ≤ t := (abs_nonneg _).trans (HB 0)
  have he : ∑ j, x j • B j = x := by
    simpa only [B,EuclideanSpace.basisFun_repr] using B.sum_repr x
  have upper : f x ≤ weight x * t := calc
    f x = ∑ j, x j * f (B j) := by conv_lhs => rw [← he]; simp
    _ ≤ ∑ j, |x j| * t := Finset.sum_le_sum fun j _ =>
      (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (HB j) (abs_nonneg _)))
    _ = _ := (Finset.sum_mul ..).symm
  have hb : weight x ≤ 1 := hx
  exact hfx.not_ge (upper.trans (by nlinarith))

private theorem opposite (s t : Bool) (hne : s ≠ t) {x y : ℝ}
    (hx : 1/4 < sg s * x) (hy : 1/4 < sg t * y) :
    |x+y| ≤ |x| + |y| - 1/2 := by
  cases s <;> cases t <;> simp_all [sg] <;>
    rw [abs_le] <;> constructor <;> linarith [le_abs_self x, neg_le_abs x, le_abs_self y, neg_le_abs y]

theorem cross_midpoint {a b : Facet} (h : a ≠ b) {x y : E}
    (hx : x ∈ patch a) (hy : y ∈ patch b) : (1/2 : ℝ) • (x+y) ∈ core := by
  obtain ⟨j,hj⟩ : ∃ j, a j ≠ b j := by simpa [funext_iff] using h
  have hj' := opposite _ _ hj (hx.2 j) (hy.2 j)
  have bounds (i : Fin 3) : |x i + y i| ≤ |x i| + |y i| - (if i=j then 1/2 else 0) := by
    by_cases hi : i=j
    · simpa [hi] using hj'
    · simpa [hi] using abs_add_le (x i) (y i)
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bounds i)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,
    if_true] at sum
  change (∑ i, |((1/2:ℝ) • (x+y)) i|) ≤ 3/4
  simp only [PiLp.smul_apply, PiLp.add_apply,smul_eq_mul,abs_mul,
    abs_of_nonneg (show 0 ≤ (1/2:ℝ) by norm_num),← Finset.mul_sum]
  have hx' := hx.1
  have hy' := hy.1
  change ∑ i, |x i| = 1 at hx'
  change ∑ i, |y i| = 1 at hy'
  linarith

theorem missed_patch {ι : Type*} (f : ι → E →L[ℝ] ℝ) (t : ι → ℝ)
    (sep : Pairwise fun i j => Disjoint (cut (f i) (t i)) (cut (f j) (t j)))
    (avoid : ∀ i, Disjoint (cut (f i) (t i)) core) :
    ∃ a, Disjoint (patch a) (⋃ i, cut (f i) (t i)) := by
  classical
  by_contra! h
  have witness (a : Facet) : ∃ i x, x ∈ patch a ∧ x ∈ cut (f i) (t i) := by
    obtain ⟨x,hx,hU⟩ := Set.not_disjoint_iff.mp (h a)
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hU
    exact ⟨i,x,hx,hi⟩
  choose idx x hp hc using witness
  choose v hv using fun a => cut_has_vertex _ _ ⟨x a,hc a⟩
  have inj : Function.Injective v := by
    intro a b he
    have hi : idx a = idx b := by
      by_contra hn
      exact Set.disjoint_left.mp (sep hn) (hv a) (he ▸ hv b)
    by_contra hn
    have hc' : x b ∈ cut (f (idx a)) (t (idx a)) := hi ▸ hc b
    have hm := cross_midpoint hn (hp a) (hp b)
    apply Set.disjoint_left.mp (avoid (idx a)) _ hm
    constructor
    · change weight _ ≤ 1
      exact (show weight _ ≤ 3/4 from hm).trans (by norm_num)
    · have ha := (hc a).2
      have hb := hc'.2
      simp only [map_smul,map_add,smul_eq_mul]
      linarith
  have card := Fintype.card_le_of_injective v inj
  norm_num [Facet,Vertex,Fintype.card_fun] at card

def flatten (x : E) : ℝ × ℝ := (|x 0|, |x 1|)

private theorem flatten_lip : LipschitzWith 1 flatten := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [flatten,Prod.dist_eq,NNReal.coe_one,one_mul,max_le_iff]
  exact ⟨(dist_norm_norm_le (x 0) (y 0)).trans (PiLp.dist_apply_le x y 0),
    (dist_norm_norm_le (x 1) (y 1)).trans (PiLp.dist_apply_le x y 1)⟩

def square : Set (ℝ × ℝ) := Ioo (3/10) (1/3) ×ˢ Ioo (3/10) (1/3)

theorem square_image (b : Facet) : square ⊆ flatten '' patch b := by
  rintro ⟨u,v⟩ ⟨hu,hv⟩
  obtain ⟨hu,hu'⟩ := hu
  obtain ⟨hv,hv'⟩ := hv
  let w := 1-u-v
  have h1 : 0 < u := by linarith
  have h2 : 0 < v := by linarith
  have h3 : 1/4 < w := by dsimp [w]; linarith
  let x : E := WithLp.toLp 2 ![sg (b 0)*u, sg (b 1)*v, sg (b 2)*w]
  refine ⟨x,⟨?_,?_⟩,?_⟩
  · simp [weight,x,Fin.sum_univ_three,abs_mul,abs_sg,abs_of_pos h1,abs_of_pos h2,
      abs_of_pos (show 0 < w by linarith),w]
  · intro j
    fin_cases j <;> simp [x,← mul_assoc,sq_sg] <;> linarith
  · simp [flatten,x,abs_mul,abs_sg,abs_of_pos h1,abs_of_pos h2]

theorem patch_area (b : Facet) : ENNReal.ofReal (1/900) ≤ μH[2] (patch b) := by
  have h := (measure_mono (μ := μH[2]) (square_image b)).trans
    (flatten_lip.hausdorffMeasure_image_le (d := 2) (by norm_num) (patch b))
  rw [hausdorffMeasure_prod_real] at h
  rw [square, Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/3-3/10),
    show ((1:ℝ)/3-3/10)* (1/3-3/10) = 1/900 by norm_num] at h
  simpa only [ENNReal.coe_one,ENNReal.one_rpow,one_mul] using h


theorem missed_area {ι : Type*} (f : ι → E →L[ℝ] ℝ) (t : ι → ℝ)
    (sep : Pairwise fun i j => Disjoint (cut (f i) (t i)) (cut (f j) (t j)))
    (avoid : ∀ i, Disjoint (cut (f i) (t i)) core) :
    ENNReal.ofReal (1/900) ≤ μH[2] ({x : E | weight x = 1} \ ⋃ i, cut (f i) (t i)) := by
  obtain ⟨a,ha⟩ := missed_patch f t sep avoid
  exact (patch_area a).trans (measure_mono fun x hx => ⟨hx.1,fun h => Set.disjoint_left.mp ha hx h⟩)

def domain : Set E := {x | weight x < 1}

private theorem weight_cont : Continuous weight := by
  unfold weight
  fun_prop

private theorem weight_smul (r : ℝ) (x : E) : weight (r • x) = |r| * weight x := by
  simp [weight, PiLp.smul_apply,abs_mul,Finset.mul_sum]

private theorem weight_add (x y : E) : weight (x+y) ≤ weight x + weight y := by
  simp only [weight,PiLp.add_apply,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => abs_add_le _ _)

private theorem norm_le_weight (x : E) : ‖x‖ ≤ weight x := by
  let B := EuclideanSpace.basisFun (Fin 3) ℝ
  have he : ∑ j, x j • B j = x := by
    simpa only [B,EuclideanSpace.basisFun_repr] using B.sum_repr x
  calc
    _ = ‖∑ j, x j • B j‖ := congrArg norm he.symm
    _ ≤ ∑ j, ‖x j • B j‖ := norm_sum_le _ _
    _ = _ := by simp [B,weight,norm_smul]

theorem open_domain : IsOpen domain := isOpen_lt weight_cont continuous_const

theorem convex_domain : Convex ℝ domain := by
  intro x hx y hy a b ha hb hab
  change weight x < 1 at hx
  change weight y < 1 at hy
  change weight (a • x + b • y) < 1
  have h := weight_add (a • x) (b • y)
  rw [weight_smul,weight_smul,abs_of_nonneg ha,abs_of_nonneg hb] at h
  apply h.trans_lt
  rcases eq_or_lt_of_le ha with e | e
  · rw [← e] at hab ⊢
    simp only [zero_add,zero_mul] at hab ⊢
    simpa [hab] using hy
  · nlinarith [mul_pos e (sub_pos.mpr hx),mul_nonneg hb (sub_nonneg.mpr hy.le)]

theorem compact_core : IsCompact core := by
  apply (isCompact_closedBall (0:E) (3/4)).of_isClosed_subset
    (isClosed_le weight_cont continuous_const)
  intro x hx
  simpa only [Metric.mem_closedBall,dist_zero_right] using (norm_le_weight x).trans hx

theorem core_inside : core ⊆ domain := fun _ hx => (show _ ≤ (3/4:ℝ) from hx).trans_lt (by norm_num)

theorem bounded_domain : Bornology.IsBounded domain := by
  apply (Metric.isBounded_closedBall (x := (0 : E)) (r := 1)).subset
  intro x hx
  simpa only [Metric.mem_closedBall,dist_zero_right] using (norm_le_weight x).trans (show weight x < 1 from hx).le

theorem closure_domain : closure domain = body := by
  apply Set.Subset.antisymm
  · exact closure_minimal (t := body) (s := domain) (fun x hx => (show weight x < 1 from hx).le)
      (isClosed_le weight_cont continuous_const)
  intro x hx
  have hlim : (1:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo (by norm_num)]; exact ⟨zero_le_one, le_rfl⟩
  have h := map_mem_closure (f := fun r : ℝ => r • x) (continuous_id.smul continuous_const) hlim
    (t := domain) (by
      intro r hr
      change weight (r • x) < 1
      rw [weight_smul,abs_of_pos hr.1]
      have hb : weight x ≤ 1 := hx
      nlinarith [mul_nonneg hr.1.le (sub_nonneg.mpr hb), hr.2])
  simpa only [one_smul] using h

theorem frontier_domain : frontier domain = {x : E | weight x = 1} := by
  rw [frontier, open_domain.interior_eq,closure_domain]
  ext x
  change (weight x ≤ 1 ∧ ¬ weight x < 1) ↔ weight x = 1
  exact ⟨fun h => le_antisymm h.1 (le_of_not_gt h.2),by rintro h; simp [h]⟩

end OctaCups
#print axioms OctaCups.missed_area
#print axioms OctaCups.frontier_domain

namespace OctaCups
open OMA.S_mo_327324 Set MeasureTheory

theorem not_canPeel_domain : ¬ CanPeel domain := by
  intro peel
  obtain ⟨m,C,hC,hd,harea⟩ := peel core compact_core core_inside (1/900) (by norm_num)
  choose f t _ _ eq using fun i => (isCup_iff_halfspace convex_domain).mp (hC i).1
  have H (i : Fin m) : C i = cut (f i) (t i) := by
    rw [eq i,closure_domain]
    rfl
  have lower := missed_area f t (fun {i j} hij => by simpa only [← H] using hd hij)
    (fun i => by simpa only [← H] using (hC i).2)
  rw [frontier_domain] at harea
  simp_rw [← H] at lower
  norm_num at harea lower
  exact harea.not_ge lower

theorem exists_convex_counterexample :
    ∃ (n : ℕ) (D : Set (Space n)), 0 < n ∧ D.Nonempty ∧ IsOpen D ∧
      Bornology.IsBounded D ∧ Convex ℝ D ∧ ¬ CanPeel D := by
  refine ⟨3,domain,by decide,⟨0,?_⟩,open_domain,bounded_domain,convex_domain,not_canPeel_domain⟩
  simp [domain,weight]

end OctaCups
#print axioms OctaCups.exists_convex_counterexample
