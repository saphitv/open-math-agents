import Mathlib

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
