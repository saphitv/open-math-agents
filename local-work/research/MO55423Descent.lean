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
