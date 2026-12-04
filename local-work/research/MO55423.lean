import Mathlib

/-! Finite Galois descent and the orbit trace of a point on a Weierstrass curve. -/

namespace MO55423.Descent

open WeierstrassCurve.Affine
open scoped BigOperators

variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Algebra K L]
variable (E : WeierstrassCurve.Affine K)

noncomputable abbrev act (σ : L ≃ₐ[K] L) := Point.map (W' := E) σ.toAlgHom
noncomputable abbrev includePoint := Point.map (W' := E) (Algebra.ofId K L)

variable [FiniteDimensional K L] [IsGalois K L]

theorem descends_iff (P : (E⁄L).Point) :
    (∃ Q : (E⁄K).Point, includePoint E Q = P) ↔ ∀ σ : L ≃ₐ[K] L, act E σ P = P := by
  constructor
  · rintro ⟨Q,rfl⟩ σ
    exact Point.map_baseChange σ.toAlgHom Q
  · intro fixed
    cases P with
    | zero => exact ⟨0,rfl⟩
    | some x y h =>
      have hx (σ : L ≃ₐ[K] L) : σ x = x := (Point.some.inj (fixed σ)).1
      have hy (σ : L ≃ₐ[K] L) : σ y = y := (Point.some.inj (fixed σ)).2
      obtain ⟨a,rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) x).mpr hx
      obtain ⟨b,rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) y).mpr hy
      refine ⟨.some a b ?_,rfl⟩
      exact (E.baseChange_nonsingular (Algebra.ofId K L).injective a b).mp h

noncomputable def conjugates (P : (E⁄L).Point) : Finset (E⁄L).Point := by
  classical exact Finset.univ.image fun σ : L ≃ₐ[K] L => act E σ P

omit [DecidableEq K] [FiniteDimensional K L] [IsGalois K L] in
private theorem act_act (σ τ : L ≃ₐ[K] L) (P : (E⁄L).Point) :
    act E σ (act E τ P) = act E (σ * τ) P := by
  rw [act,act,Point.map_map]
  rfl

omit [DecidableEq K] [IsGalois K L] in
theorem trace_fixed (P : (E⁄L).Point) (σ : L ≃ₐ[K] L) :
    act E σ (∑ Q ∈ conjugates E P, Q) = ∑ Q ∈ conjugates E P, Q := by
  classical
  have perm : (conjugates E P).image (act E σ) = conjugates E P := by
    ext Q
    simp only [conjugates, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_,⟨τ,rfl⟩,rfl⟩
      exact ⟨σ*τ,(act_act E σ τ P).symm⟩
    · rintro ⟨τ,rfl⟩
      exact ⟨act E (σ⁻¹*τ) P,⟨σ⁻¹*τ,rfl⟩,by simp [act_act]⟩
  rw [map_sum]
  calc
    _ = ∑ Q ∈ (conjugates E P).image (act E σ), Q := by
      symm
      exact Finset.sum_image fun _ _ _ _ h => Point.map_injective σ.toAlgHom h
    _ = _ := by rw [perm]

/-- The trace using each distinct conjugate once is a unique base-field point. -/
theorem existsUnique_orbit_trace (P : (E⁄L).Point) :
    ∃! Q : (E⁄K).Point, includePoint E Q = ∑ R ∈ conjugates E P, R := by
  obtain ⟨Q,hQ⟩ := (descends_iff E _).mpr (trace_fixed E P)
  exact ⟨Q,hQ,fun R hR => Point.map_injective (Algebra.ofId K L) (hR.trans hQ.symm)⟩

/-- Count the automorphisms fixing the point. -/
noncomputable def stabilizerSize (P : (E⁄L).Point) : ℕ := by
  classical exact (Finset.univ.filter (fun σ : L ≃ₐ[K] L => act E σ P = P)).card

omit [DecidableEq K] [IsGalois K L] in
theorem stabilizerSize_pos (P : (E⁄L).Point) : 0 < stabilizerSize E P := by
  classical
  apply Finset.card_pos.mpr
  refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  exact Point.map_id (W' := E) P

omit [DecidableEq K] [IsGalois K L] in
theorem sum_automorphisms (P : (E⁄L).Point) :
    ∑ σ : L ≃ₐ[K] L, act E σ P = stabilizerSize E P • ∑ Q ∈ conjugates E P, Q := by
  classical
  let fiber (Q : (E⁄L).Point) := Finset.univ.filter (fun σ : L ≃ₐ[K] L => act E σ P = Q)
  have mem (σ : L ≃ₐ[K] L) : act E σ P ∈ conjugates E P :=
    Finset.mem_image.mpr ⟨σ,Finset.mem_univ _,rfl⟩
  have card (τ : L ≃ₐ[K] L) : (fiber P).card = (fiber (act E τ P)).card := by
    apply Finset.card_bij' (fun σ _ => τ*σ) (fun σ _ => τ⁻¹*σ)
    · intro σ hσ
      apply Finset.mem_filter.mpr
      rw [← act_act, (Finset.mem_filter.mp hσ).2]
      exact ⟨Finset.mem_univ _,rfl⟩
    · intro σ hσ
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rw [← act_act, (Finset.mem_filter.mp hσ).2, act_act, inv_mul_cancel]
      exact Point.map_id (W' := E) P
    · intro _ _; simp
    · intro _ _; simp
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := conjugates E P)
    (g := fun σ : L ≃ₐ[K] L => act E σ P) (fun σ _ => mem σ) (fun σ => act E σ P), Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro Q hQ
  obtain ⟨τ,_,rfl⟩ := Finset.mem_image.mp hQ
  calc
    _ = ∑ _σ ∈ fiber (act E τ P), act E τ P :=
      Finset.sum_congr rfl fun _ hσ => (Finset.mem_filter.mp hσ).2
    _ = (fiber P).card • act E τ P := by rw [Finset.sum_const, card τ]
    _ = _ := rfl

omit [DecidableEq K] [IsGalois K L] in
theorem whole_sum_torsion_iff (P : (E⁄L).Point) :
    IsOfFinAddOrder (∑ σ : L ≃ₐ[K] L, act E σ P) ↔
    IsOfFinAddOrder (∑ Q ∈ conjugates E P, Q) := by
  rw [sum_automorphisms]
  exact ⟨fun h => h.of_nsmul (stabilizerSize_pos E P).ne', fun h => h.nsmul⟩

end MO55423.Descent
#print axioms MO55423.Descent.existsUnique_orbit_trace
#print axioms MO55423.Descent.whole_sum_torsion_iff


/-!
MathOverflow 55423. Galois-orbit trace and the obstruction from a conjugate
Fricke partner. The geometric input is the relation Q = T - P, with T rational
torsion. Each distinct conjugate is included once regardless of field of definition.
-/

namespace MO55423Trace

open WeierstrassCurve
open WeierstrassCurve.Affine
open scoped BigOperators

variable (E : WeierstrassCurve.Affine ℚ) (K : Type*) [Field K] [Algebra ℚ K]
  [DecidableEq K] [FiniteDimensional ℚ K]

abbrev Pt (F : Type*) [Field F] [Algebra ℚ F] := (E.baseChange F).Point

variable {K}
noncomputable abbrev conj (σ : K ≃ₐ[ℚ] K) : Pt E K →+ Pt E K :=
  Point.map σ.toAlgHom

omit [FiniteDimensional ℚ K] in
private theorem conj_comp (σ τ : K ≃ₐ[ℚ] K) (P : Pt E K) :
    conj E σ (conj E τ P) = conj E (τ.trans σ) P :=
  Point.map_map τ.toAlgHom σ.toAlgHom P

noncomputable def conjugates (P : Pt E K) : Finset (Pt E K) := by
  classical exact Finset.univ.image (fun σ : K ≃ₐ[ℚ] K => conj E σ P)

@[simp] theorem mem_conjugates (P Q : Pt E K) :
    Q ∈ conjugates E P ↔ ∃ σ : K ≃ₐ[ℚ] K, conj E σ P = Q := by
  classical simp [conjugates]

noncomputable def trace (P : Pt E K) : Pt E K := ∑ Q ∈ conjugates E P, Q

private theorem conjugates_conj (τ : K ≃ₐ[ℚ] K) (P : Pt E K) :
    conjugates E (conj E τ P) = conjugates E P := by
  ext Q
  simp only [mem_conjugates]
  constructor
  · rintro ⟨σ,rfl⟩
    exact ⟨τ.trans σ,(conj_comp E σ τ P).symm⟩
  · rintro ⟨σ,rfl⟩
    refine ⟨τ.symm.trans σ,?_⟩
    rw [conj_comp]
    have e : τ.trans (τ.symm.trans σ) = σ := by
      ext x
      change σ (τ.symm (τ x)) = σ x
      rw [τ.symm_apply_apply]
    rw [e]

noncomputable abbrev rational (T : Pt E ℚ) : Pt E K :=
  Point.baseChange ℚ K T

omit [FiniteDimensional ℚ K] in
private theorem conj_rational (τ : K ≃ₐ[ℚ] K) (T : Pt E ℚ) :
    conj E τ (rational E T) = rational E T :=
  Point.map_baseChange τ.toAlgHom T

/-- Distinct conjugates of a reflected point are precisely the reflections of the
distinct conjugates of the original point. -/
theorem conjugates_partner (T : Pt E ℚ) (P : Pt E K) :
    conjugates E (rational E T - P) = (conjugates E P).map
      ⟨fun Q => rational E T - Q, fun _ _ h => sub_right_injective h⟩ := by
  classical
  ext Q
  simp only [mem_conjugates, map_sub, conj_rational, Finset.mem_map]
  constructor
  · rintro ⟨σ,rfl⟩
    exact ⟨_,⟨σ,rfl⟩,rfl⟩
  · rintro ⟨_,⟨σ,rfl⟩,rfl⟩
    exact ⟨σ,rfl⟩

/-- The two partner traces are opposite modulo rational torsion. -/
theorem trace_partner (T : Pt E ℚ) (P : Pt E K) :
    trace E (rational E T - P) + trace E P = (conjugates E P).card • rational E T := by
  classical
  simp only [trace, conjugates_partner, Finset.sum_map]
  change (∑ Q ∈ conjugates E P, ((rational E T : Pt E K) - Q)) + (∑ Q ∈ conjugates E P, Q) = (conjugates E P).card • rational E T
  rw [Finset.sum_sub_distrib, Finset.sum_const, sub_add_cancel]

/-- A conjugate Fricke partner forces the trace to be annihilated by twice any
annihilator of the translating rational point. -/
theorem self_partner (T : Pt E ℚ) (P : Pt E K) (m : ℕ) (hT : m • T = 0)
    (h : rational E T - P ∈ conjugates E P) :
    (2 : ℕ) • trace E P = (conjugates E P).card • rational E T ∧
    (2*m) • trace E P = 0 := by
  obtain ⟨τ,hτ⟩ := (mem_conjugates E _ _).mp h
  have eq : trace E (rational E T - P) = trace E P := by
    rw [← hτ,trace,conjugates_conj,trace]
  have eq2 := trace_partner E T P
  rw [eq,← two_nsmul] at eq2
  refine ⟨eq2,?_⟩
  have hz : m • (rational E T : Pt E K) = 0 := by
    simp only [rational,← map_nsmul,hT,map_zero]
  rw [mul_nsmul,eq2,smul_comm m (conjugates E P).card,hz,nsmul_zero]

/-- A non-torsion trace requires separate Galois orbits for the paired points. -/
theorem orbit_disjoint_of_infinite_trace (T : Pt E ℚ) (P : Pt E K)
    (m : ℕ) (hm : 0 < m) (hT : m • T = 0)
    (hinf : ∀ n : ℕ, 0 < n → n • trace E P ≠ 0) :
    Disjoint (conjugates E P) (conjugates E (rational E T - P)) := by
  apply Finset.disjoint_left.mpr
  intro Q hP hQ
  obtain ⟨σ,hσ⟩ := (mem_conjugates E _ _).mp hP
  obtain ⟨τ,hτ⟩ := (mem_conjugates E _ _).mp hQ
  have same : conjugates E (rational E T - P) = conjugates E P := by
    calc
      _ = conjugates E Q := by rw [← hτ,conjugates_conj]
      _ = _ := by rw [← hσ,conjugates_conj]
  have self : rational E T - P ∈ conjugates E P := by
    rw [← same,mem_conjugates]
    refine ⟨AlgEquiv.refl,?_⟩
    exact Point.map_id _
  exact hinf (2*m) (by positivity) (self_partner E T P m hT self).2

end MO55423Trace
#print axioms MO55423Trace.self_partner
#print axioms MO55423Trace.orbit_disjoint_of_infinite_trace

namespace MO55423

open WeierstrassCurve.Affine
open MO55423Trace

variable (E : WeierstrassCurve.Affine ℚ) {K : Type*} [Field K] [Algebra ℚ K]
  [DecidableEq K] [FiniteDimensional ℚ K] [IsGalois ℚ K]

/-- The trace as a point defined over ℚ. -/
noncomputable def rationalTrace (P : Pt E K) : Pt E ℚ :=
  (Descent.existsUnique_orbit_trace E P).choose

theorem rationalTrace_spec (P : Pt E K) :
    rational E (rationalTrace E P) = trace E P :=
  (Descent.existsUnique_orbit_trace E P).choose_spec.1

theorem rationalTrace_partner (T : Pt E ℚ) (P : Pt E K) :
    rationalTrace E (rational E T - P) + rationalTrace E P = (conjugates E P).card • T := by
  apply Point.map_injective (W' := E) (Algebra.ofId ℚ K)
  rw [map_add,map_nsmul]
  change rational E (rationalTrace E (rational E T - P)) + rational E (rationalTrace E P) = _
  rw [rationalTrace_spec,rationalTrace_spec]
  exact trace_partner E T P

theorem rationalTrace_self_partner (T : Pt E ℚ) (P : Pt E K)
    (m : ℕ) (hT : m • T = 0) (h : rational E T - P ∈ conjugates E P) :
    (2*m) • rationalTrace E P = 0 := by
  apply Point.map_injective (W' := E) (Algebra.ofId ℚ K)
  rw [map_nsmul,map_zero]
  change (2*m) • rational E (rationalTrace E P) = 0
  rw [rationalTrace_spec]
  exact (self_partner E T P m hT h).2

end MO55423
#print axioms MO55423.rationalTrace_partner
#print axioms MO55423.rationalTrace_self_partner


/-!
An exhaustive arithmetic search for a rational point of infinite order.
The only external input for soundness is the rational torsion bound (Mazur,
Modular curves and the Eisenstein ideal, Theorem 7′, https://doi.org/10.1007/BF02684339).
This does not assert that such a point is a trace from a modular parametrization.
-/

namespace RationalPointSearch

abbrev Curve := WeierstrassCurve.Affine ℚ

/-- Fractions of numerator bounded in absolute value by B and positive denominator at most B. -/
def grid (B : ℕ) : Finset ℚ :=
  ((Finset.range (2*B+1)) ×ˢ (Finset.range B)).image
    (fun q : ℕ × ℕ => (((q.1 : ℤ) - B : ℤ) : ℚ) / ((q.2+1 : ℕ) : ℚ))

def height (q : ℚ) : ℕ := max q.num.natAbs q.den

theorem mem_grid_of_height_le {q : ℚ} {B : ℕ} (h : height q ≤ B) : q ∈ grid B := by
  obtain ⟨hn,hd⟩ := max_le_iff.mp h
  have h' : |q.num| ≤ (B : ℤ) := Int.natCast_natAbs q.num ▸ (Int.ofNat_le.mpr hn)
  obtain ⟨lo,hi⟩ := abs_le.mp h'
  have denpos := q.den_pos
  have en : (((q.num+B).toNat : ℤ) - B) = q.num := by omega
  have ed : q.den-1+1 = q.den := by omega
  apply Finset.mem_image.mpr
  refine ⟨((q.num+B).toNat,q.den-1),Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by dsimp;omega), Finset.mem_range.mpr (by dsimp;omega)⟩,?_⟩
  change ((((q.num + B).toNat : ℤ) - B : ℤ) : ℚ) / ((q.den-1+1 : ℕ) : ℚ) = q
  rw [en,ed,q.num_div_den]

/-- A direct coordinate check avoids evaluating a bivariate polynomial data structure. -/
private def Regular (E : Curve) (x y : ℚ) : Prop :=
  y^2 + E.a₁*x*y + E.a₃*y = x^3 + E.a₂*x^2 + E.a₄*x + E.a₆ ∧
  (E.a₁*y - (3*x^2 + 2*E.a₂*x + E.a₄) ≠ 0 ∨ 2*y + E.a₁*x + E.a₃ ≠ 0)

private instance (E : Curve) (x y : ℚ) : Decidable (Regular E x y) := by
  unfold Regular
  infer_instance

private theorem regular_iff (E : Curve) (x y : ℚ) : Regular E x y ↔ E.Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
  rfl

private def affine {E : Curve} : E.Point → Bool
  | .zero => false
  | .some .. => true

private theorem affine_iff {E : Curve} (P : E.Point) : affine P = true ↔ P ≠ 0 := by
  cases P with
  | zero => simp [affine, WeierstrassCurve.Affine.Point.zero_def]
  | some _ _ h => simp [affine, WeierstrassCurve.Affine.Point.some_ne_zero h]

/-- Test twelve small multiples instead of computing a single very large multiple. -/
def passes {E : Curve} (P : E.Point) : Bool :=
  (List.range 12).all (fun i => affine ((i+1) • P))

theorem passes_iff {E : Curve} (P : E.Point) :
    passes P = true ↔ ∀ n : ℕ, 0 < n → n ≤ 12 → n • P ≠ 0 := by
  simp only [passes, List.all_eq_true, List.mem_range, affine_iff]
  constructor
  · intro h n hn hb
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact h i (by omega)
  · intro h i hi
    exact h _ (by omega) (by omega)

def accepts (E : Curve) (x y : ℚ) : Bool :=
  if h : Regular E x y then passes (.some x y ((regular_iff E x y).mp h) : E.Point) else false

/-- The executable search returns coordinates together as a finite set. -/
def search (E : Curve) (B : ℕ) : Finset (ℚ × ℚ) :=
  ((grid B) ×ˢ (grid B)).filter (fun xy => accepts E xy.1 xy.2)

theorem search_sound (E : Curve)
    (bound : ∀ P : E.Point, IsOfFinAddOrder P → addOrderOf P ≤ 12)
    {B : ℕ} {x y : ℚ} (found : (x,y) ∈ search E B) :
    ∃ h : E.Nonsingular x y, ¬ IsOfFinAddOrder (.some x y h : E.Point) := by
  have ha : accepts E x y = true := (Finset.mem_filter.mp found).2
  unfold accepts at ha
  split at ha
  next h =>
    let P : E.Point := .some x y ((regular_iff E x y).mp h)
    refine ⟨(regular_iff E x y).mp h,fun ht => ?_⟩
    exact (passes_iff P).mp ha _ ht.addOrderOf_pos (bound P ht) (addOrderOf_nsmul_eq_zero P)
  next => contradiction

/-- The rank assumption proves success at a finite height without any torsion bound. -/
theorem search_eventually_nonempty (E : Curve) (rank : 1 ≤ Module.finrank ℤ E.Point) :
    ∃ B₀ : ℕ, ∀ B ≥ B₀, (search E B).Nonempty := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank rank
  have inf : ¬ IsOfFinAddOrder (v 0) := by
    intro ht
    obtain ⟨n,hn,he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
    have hz : (n : ℤ) = 0 := hv.eq_zero_of_smul_mem_span 0 n (by
      rw [Nat.cast_smul_eq_nsmul, he]
      exact Submodule.zero_mem _)
    omega
  generalize hP : v 0 = P at inf
  cases P with
  | zero => exact False.elim (inf IsOfFinAddOrder.zero)
  | some x y hg =>
    refine ⟨max (height x) (height y), fun B hB => ⟨(x,y),?_⟩⟩
    obtain ⟨hx,hy⟩ := max_le_iff.mp hB
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨mem_grid_of_height_le hx,mem_grid_of_height_le hy⟩,?_⟩
    change accepts E x y = true
    rw [accepts,dif_pos ((regular_iff E x y).mpr hg),passes_iff]
    exact fun n hn _ he => inf (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hn,he⟩)

private theorem exists_height (E : Curve) (rank : 1 ≤ Module.finrank ℤ E.Point) :
    ∃ B, (search E B).Nonempty := by
  obtain ⟨B,hB⟩ := search_eventually_nonempty E rank
  exact ⟨B,hB B le_rfl⟩

/-- Searches successive boxes and returns all certificates in the first nonempty box. -/
def firstHits (E : Curve) (rank : 1 ≤ Module.finrank ℤ E.Point) :
    {s : Finset (ℚ × ℚ) // s.Nonempty} :=
  ⟨search E (Nat.find (exists_height E rank)),Nat.find_spec (exists_height E rank)⟩

theorem firstHits_sound (E : Curve) (rank : 1 ≤ Module.finrank ℤ E.Point)
    (bound : ∀ P : E.Point, IsOfFinAddOrder P → addOrderOf P ≤ 12)
    {x y : ℚ} (h : (x,y) ∈ (firstHits E rank).val) :
    ∃ hg : E.Nonsingular x y, ¬ IsOfFinAddOrder (.some x y hg : E.Point) :=
  search_sound E bound h

/-- Take a deterministic pair in the first successful box. -/
def selectPair (s : Finset (ℚ × ℚ)) (hs : s.Nonempty) : {p // p ∈ s} := by
  let ordered := s.image (toLex : ℚ × ℚ → ℚ ×ₗ ℚ)
  have hn : ordered.Nonempty := hs.image _
  let m := ordered.min' hn
  refine ⟨ofLex m,?_⟩
  obtain ⟨p,hp,hm⟩ := Finset.mem_image.mp (ordered.min'_mem hn)
  change toLex p = m at hm
  simpa only [← hm,ofLex_toLex] using hp

/-- Under the rational torsion bound, return one point with its infinite-order proof. -/
def construct (E : Curve) (rank : 1 ≤ Module.finrank ℤ E.Point)
    (bound : ∀ P : E.Point, IsOfFinAddOrder P → addOrderOf P ≤ 12) :
    {P : E.Point // ¬ IsOfFinAddOrder P} := by
  let hits := firstHits E rank
  let point := selectPair hits.val hits.property
  have cert := firstHits_sound E rank bound point.property
  have hg : E.Nonsingular point.val.1 point.val.2 := cert.choose
  exact ⟨.some _ _ hg,cert.choose_spec⟩

/-- The rational Weierstrass model y²+y=x³+x²−2x. -/
def sample : Curve := ⟨0,1,1,-2,0⟩

theorem sample_discriminant : sample.Δ = 389 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
theorem sample_accepts : accepts sample 0 0 = true := by decide +kernel

end RationalPointSearch
#print axioms RationalPointSearch.construct
#print axioms RationalPointSearch.search_sound
#print axioms RationalPointSearch.search_eventually_nonempty
#print axioms RationalPointSearch.sample_accepts
#eval (RationalPointSearch.search RationalPointSearch.sample 1).card
#eval (RationalPointSearch.selectPair (RationalPointSearch.search RationalPointSearch.sample 1)
  (by decide +kernel)).val


/-! A direct infinite-order proof for (0,0) on y²+y=x³+x²−2x, using 2-adic growth. -/
namespace MO55423.Explicit

abbrev E : WeierstrassCurve.Affine ℚ := ⟨0,1,1,-2,0⟩
open WeierstrassCurve.Affine

local notation "norm₂" => padicNorm 2

private theorem norm_pow (x : ℚ) (n : ℕ) : norm₂ (x^n) = norm₂ x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ,padicNorm.mul,ih]

private def num (x : ℚ) := x^4 + (4*x^2 + ((-2)*x + 3))
private def den (x : ℚ) := 4*x^3 + (4*x^2 + ((-8)*x + 1))

private theorem norm_num_den (x : ℚ) (hx : 4 ≤ norm₂ x) :
    norm₂ (num x) = norm₂ x ^ 4 ∧ norm₂ (den x) = (1/4)*norm₂ x ^ 3 := by
  let u := norm₂ x
  have hu : 4 ≤ u := hx
  have c2 : norm₂ (-2) = 1/2 := by decide +kernel
  have c3 : norm₂ 3 = 1 := by decide +kernel
  have c4 : norm₂ 4 = 1/4 := by decide +kernel
  have c8 : norm₂ (-8) = 1/8 := by decide +kernel
  have c1 : norm₂ 1 = 1 := by decide +kernel
  have n2 : 16 ≤ u^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0 ≤ u+4)]
  have n3 : 4*u^2 ≤ u^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg u)]
  have n4 : 4*u^3 ≤ u^4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ u^3 by positivity)]
  have small (a b ca cb : ℚ) (ha : norm₂ a = ca) (hb : norm₂ b = cb) :
      norm₂ (4*x^2 + (a*x+b)) ≤ (1/4)*u^2 + (ca*u + cb) := by
    calc
      _ ≤ norm₂ (4*x^2) + norm₂ (a*x+b) := padicNorm.triangle_ineq ..
      _ ≤ norm₂ (4*x^2) + (norm₂ (a*x) + norm₂ b) := by
        gcongr
        exact padicNorm.triangle_ineq ..
      _ = _ := by simp only [padicNorm.mul, norm_pow, ha,hb,c4,u]
  have aux : u ≤ u^2 := by nlinarith [mul_nonneg (show 0 ≤ u by linarith) (show 0 ≤ u-1 by linarith)]
  constructor
  · have h := small _ _ _ _ c2 c3
    have lt : norm₂ (4*x^2 + ((-2)*x + 3)) < norm₂ (x^4) := by
      rw [norm_pow]; change _ < u^4; linarith
    rw [num, padicNorm.add_eq_max_of_ne lt.ne', max_eq_left lt.le,norm_pow]
  · have h := small _ _ _ _ c8 c1
    have lt : norm₂ (4*x^2 + ((-8)*x + 1)) < norm₂ (4*x^3) := by
      rw [padicNorm.mul,c4,norm_pow]; change _ < (1/4)*u^3; linarith
    rw [den, padicNorm.add_eq_max_of_ne lt.ne', max_eq_left lt.le,padicNorm.mul,c4,norm_pow]

def size : E.Point → ℚ
  | .zero => 0
  | .some x _ _ => norm₂ x

theorem size_double (P : E.Point) (hP : 4 ≤ size P) : size (2 • P) = 4 * size P := by
  cases P with
  | zero => norm_num [size] at hP
  | some x y h =>
    change 4 ≤ norm₂ x at hP
    obtain ⟨hn,hd⟩ := norm_num_den x hP
    have eq : y^2+y=x^3+x^2-2*x := by
      simpa [WeierstrassCurve.Affine.equation_iff,E,sub_eq_add_neg] using h.1
    have ds : den x = (2*y+1)^2 := by unfold den; nlinarith
    have dn : den x ≠ 0 := by
      intro hz
      rw [hz] at hd
      simp only [padicNorm.zero] at hd
      have hu : 0 < norm₂ x := by linarith
      have : 0 < (1/4 : ℚ)*norm₂ x^3 := by positivity
      linarith
    have yne : 2*y+1 ≠ 0 := by intro hz; apply dn; rw [ds,hz]; norm_num
    have ny : y ≠ E.negY x y := by simp [WeierstrassCurve.Affine.negY]; intro hh; apply yne; linarith
    change size (2 • (Point.some x y h)) = 4 * norm₂ x
    rw [two_nsmul,Point.add_some (fun hh => ny hh.2)]
    change norm₂ (E.addX x x (E.slope x x y y)) = 4 * norm₂ x
    have formula : E.addX x x (E.slope x x y y) = num x / den x := by
      rw [E.slope_of_Y_ne rfl ny]
      simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, zero_mul,
        mul_one,add_zero,sub_zero]
      rw [show y-(-y-1) = 2*y+1 by ring]
      rw [ds]; unfold num
      field_simp [yne]
      linear_combination (-(8*x+4))*eq
    rw [formula,padicNorm.div,hn,hd]
    field_simp [(by linarith : norm₂ x ≠ 0)]

/-- One multiple in the 2-adic region of strict growth certifies infinite order. -/
theorem infinite_of_size_multiple (Q : E.Point) (k : ℕ) (base : 4 ≤ size (k • Q)) :
    ¬IsOfFinAddOrder Q := by
  let P := k • Q
  let a : ℕ → E.Point := fun n => (2^n : ℕ) • P
  have grow (n : ℕ) : 4 ≤ size (a n) ∧ size (a n) < size (a (n+1)) := by
    have step (k : ℕ) (hk : 4 ≤ size (a k)) : size (a (k+1)) = 4 * size (a k) := by
      have e : a (k+1) = (2:ℕ) • a k := by change (2^(k+1) : ℕ) • P = 2 • (2^k : ℕ) • P; rw [pow_succ',mul_nsmul]; exact smul_comm _ _ _
      rw [e]; exact size_double _ hk
    induction n with
    | zero =>
      have hz : 4 ≤ size (a 0) := by simpa [a,P] using base
      exact ⟨hz, by rw [step 0 hz]; linarith⟩
    | succ n ih =>
      have hle := ih.1.trans ih.2.le
      exact ⟨hle, by rw [step _ hle]; linarith⟩
  have inc : StrictMono (fun n => size (a n)) := strictMono_nat_of_lt_succ fun n => (grow n).2
  intro hf
  have hP : IsOfFinAddOrder P := hf.nsmul
  have := hP.finite_multiples.to_subtype
  let g (n : ℕ) : AddSubmonoid.multiples P := ⟨a n,⟨2^n,rfl⟩⟩
  apply not_injective_infinite_finite g
  exact fun _ _ h => inc.injective (congrArg (fun q : AddSubmonoid.multiples P => size q.val) h)

def originPoint : E.Point :=
  .some 0 0 (by norm_num [WeierstrassCurve.Affine.nonsingular_iff',WeierstrassCurve.Affine.equation_iff,E])

def selectedPoint : E.Point :=
  .some (-1) 1 (by norm_num [WeierstrassCurve.Affine.nonsingular_iff',WeierstrassCurve.Affine.equation_iff,E])

/-- The 2-adic test certifies both candidate points without a rational torsion theorem. -/
theorem sample_infinite_order : ¬IsOfFinAddOrder originPoint ∧ ¬IsOfFinAddOrder selectedPoint :=
  ⟨infinite_of_size_multiple _ 5 (by decide +kernel), infinite_of_size_multiple _ 5 (by decide +kernel)⟩

end MO55423.Explicit
#print axioms MO55423.Explicit.sample_infinite_order
