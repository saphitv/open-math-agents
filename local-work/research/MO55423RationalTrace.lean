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
