import Mathlib

namespace BSDPairCertificate

open scoped BigOperators

variable {A : Type*} [AddCommGroup A] {d r : ℕ}

/-- The rows are the characters and the columns are the proposed generators. -/
def evaluationMatrix (χ : Fin r → A →+ ZMod 2) (v : Fin d → A) :
    Matrix (Fin r) (Fin d) (ZMod 2) := fun j i => χ j (v i)

/-- Every class killed by doubling has an expansion with binary coefficients. -/
def SpansTwoTorsion (v : Fin d → A) : Prop :=
  ∀ x : A, 2 • x = 0 → ∃ b : Fin d → ZMod 2, x = ∑ i, (b i).val • v i

theorem evaluationMatrix_mulVec (χ : Fin r → A →+ ZMod 2) (v : Fin d → A)
    (b : Fin d → ZMod 2) (j : Fin r) :
    (evaluationMatrix χ v).mulVec b j = χ j (∑ i, (b i).val • v i) := by
  simp [evaluationMatrix, Matrix.mulVec, dotProduct, map_nsmul, nsmul_eq_mul, mul_comm]

/-- Full column rank allows any nonzero class killed by doubling to be detected. -/
theorem detects_of_mulVec_injective (χ : Fin r → A →+ ZMod 2) (v : Fin d → A)
    (span : SpansTwoTorsion v) (hinj : Function.Injective (evaluationMatrix χ v).mulVec)
    {x : A} (hx : 2 • x = 0) (hne : x ≠ 0) : ∃ j, χ j x ≠ 0 := by
  by_contra! hall
  obtain ⟨b, hb⟩ := span x hx
  have hzero : (evaluationMatrix χ v).mulVec b = (evaluationMatrix χ v).mulVec 0 := by
    funext j
    rw [evaluationMatrix_mulVec, ← hb, hall, Matrix.mulVec_zero]
    rfl
  have hbzero := hinj hzero
  exact hne (by simpa [hbzero] using hb)

/-- A computable sufficient condition when the matrix is square. -/
theorem detects_of_det_ne_zero (χ : Fin d → A →+ ZMod 2) (v : Fin d → A)
    (span : SpansTwoTorsion v) (hdet : (evaluationMatrix χ v).det ≠ 0)
    {x : A} (hx : 2 • x = 0) (hne : x ≠ 0) : ∃ j, χ j x ≠ 0 :=
  detects_of_mulVec_injective χ v span (Matrix.mulVec_injective_of_det_ne_zero hdet) hx hne

abbrev Plane := ZMod 2 × ZMod 2

def planeCharacters : Fin 2 → Plane →+ ZMod 2 :=
  ![AddMonoidHom.snd _ _, AddMonoidHom.fst _ _]

def planeGenerators : Fin 2 → Plane := ![(1, 0), (0, 1)]

theorem plane_spans : SpansTwoTorsion planeGenerators := by
  intro x _
  refine ⟨![x.1, x.2], ?_⟩
  ext <;> simp [Fin.sum_univ_two, planeGenerators, nsmul_eq_mul]

theorem plane_det : (evaluationMatrix planeCharacters planeGenerators).det = 1 := by
  decide +revert

theorem plane_detects {x : Plane} (hne : x ≠ 0) : ∃ j, planeCharacters j x ≠ 0 := by
  apply detects_of_det_ne_zero planeCharacters planeGenerators plane_spans (by simp [plane_det]) _ hne
  ext <;> simp [nsmul_eq_mul, show (2 : ZMod 2) = 0 from rfl]

end BSDPairCertificate
