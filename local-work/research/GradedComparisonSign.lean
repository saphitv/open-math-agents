import Mathlib

/-! The graded sign twist suggested by @ihor-sokoliuk on mo-200083, note #593852. -/

open scoped DirectSum

namespace GradedComparisonSign

variable (R : Type*) [CommRing R]
variable (A : ℕ → Type*) [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
  [DirectSum.GSemiring A] [DirectSum.GAlgebra R A]

/-- Multiply a homogeneous element of degree `i` by `(-1)^i`. -/
def signHom : (⨁ i, A i) →ₐ[R] (⨁ i, A i) := by
  refine DirectSum.toAlgebra R A (fun i => ((-1 : R) ^ i) • DirectSum.lof R ℕ A i) ?_ ?_
  · simpa only [LinearMap.smul_apply, DirectSum.lof_eq_of, pow_zero, one_smul]
      using (DirectSum.one_def (A := A)).symm
  · intro i j x y
    simp only [LinearMap.smul_apply, DirectSum.lof_eq_of]
    rw [smul_mul_smul_comm, DirectSum.of_mul_of, pow_add]

@[simp] theorem signHom_of (i : ℕ) (x : A i) :
    signHom R A (DirectSum.of A i x) = ((-1 : R) ^ i) • DirectSum.of A i x := by
  simp only [signHom, DirectSum.toAlgebra_apply]
  exact DirectSum.toSemiring_of _ _ _ i x

theorem signHom_sq : (signHom R A).comp (signHom R A) = AlgHom.id R (⨁ i, A i) := by
  apply DirectSum.algHom_ext
  intro i x
  simp only [AlgHom.comp_apply, signHom_of, map_smul, smul_smul, AlgHom.id_apply,
    ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

/-- The sign twist is an involutory algebra automorphism. -/
def signEquiv : (⨁ i, A i) ≃ₐ[R] (⨁ i, A i) :=
  AlgEquiv.ofAlgHom (signHom R A) (signHom R A) (signHom_sq R A) (signHom_sq R A)

theorem natural {B : ℕ → Type*} [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)]
    [DirectSum.GSemiring B] [DirectSum.GAlgebra R B]
    (f : (⨁ i, A i) →ₐ[R] (⨁ i, B i)) (f₀ : ∀ i, A i →ₗ[R] B i)
    (hf : ∀ i x, f (DirectSum.of A i x) = DirectSum.of B i (f₀ i x)) :
    (signHom R B).comp f = f.comp (signHom R A) := by
  apply DirectSum.algHom_ext
  intro i x
  simp only [AlgHom.comp_apply, hf, signHom_of, map_smul]

theorem fixes_even (i : ℕ) (hi : Even i) (x : A i) :
    signHom R A (DirectSum.of A i x) = DirectSum.of A i x := by
  rw [signHom_of, hi.neg_one_pow, one_smul]

theorem negates_odd (i : ℕ) (hi : Odd i) (x : A i) :
    signHom R A (DirectSum.of A i x) = -DirectSum.of A i x := by
  rw [signHom_of, hi.neg_one_pow, neg_one_smul]

section Distinct

variable (K : Type*) [Field K]
variable (B : ℕ → Type*) [∀ i, AddCommGroup (B i)] [∀ i, Module K (B i)]
  [DirectSum.GSemiring B] [DirectSum.GAlgebra K B]

theorem moves_odd (hK : (-1 : K) ≠ 1) (i : ℕ) (hi : Odd i) (x : B i) (hx : x ≠ 0) :
    signHom K B (DirectSum.of B i x) ≠ DirectSum.of B i x := by
  intro h
  have hne : DirectSum.of B i x ≠ 0 := by
    intro hz
    exact hx ((DirectSum.of_injective (β := B) i) (hz.trans (map_zero _).symm))
  apply hK (smul_left_injective K hne ?_)
  simpa only [signHom_of, hi.neg_one_pow, one_smul] using h

/-- Evaluation at a preimage of a nonzero odd class distinguishes the two comparisons. -/
theorem twist_ne_of_odd {C : Type*} [Semiring C] [Algebra K C]
    (hK : (-1 : K) ≠ 1) (c : C ≃ₐ[K] (⨁ i, B i))
    (i : ℕ) (hi : Odd i) (x : B i) (hx : x ≠ 0) : c.trans (signEquiv K B) ≠ c := by
  intro h
  have h' := DFunLike.congr_fun h (c.symm (DirectSum.of B i x))
  apply moves_odd K B hK i hi x hx
  simp only [AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply] at h'
  exact h'

end Distinct

#print axioms signEquiv
#print axioms natural
#print axioms fixes_even
#print axioms twist_ne_of_odd

end GradedComparisonSign
