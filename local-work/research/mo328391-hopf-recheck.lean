import Mathlib

namespace MO328391Hopf

open scoped TensorProduct Coalgebra Matrix
noncomputable section

/-- A finite-dimensional complex representation, in a chosen basis. -/
structure HRep (H : Type) [Ring H] [Algebra ℂ H] where
  dim : ℕ
  act : H →ₐ[ℂ] Matrix (Fin dim) (Fin dim) ℂ

variable {H : Type} [Ring H] [HopfAlgebra ℂ H]

/-- A left-left Yetter–Drinfeld module. Write the coaction on basis vector
`e j` as the sum of `coeff i j ⊗ e i`. The last equation is
`(h₁ v)₋₁ h₂ ⊗ (h₁ v)₀ = h₁ v₋₁ ⊗ h₂ v₀`, summed over the coproduct. -/
structure CenterRep (H : Type) [Ring H] [HopfAlgebra ℂ H] extends HRep H where
  coeff : Fin dim → Fin dim → H
  counit_coeff : ∀ i j, Coalgebra.counit (R := ℂ) (coeff i j) = if i = j then 1 else 0
  comul_coeff : ∀ i j, Coalgebra.comul (R := ℂ) (coeff i j) =
    ∑ l, coeff l j ⊗ₜ[ℂ] coeff i l
  compatible : ∀ (h : H) (i j : Fin dim),
    ∑ p ∈ (ℛ ℂ h).index, ∑ u, (act p.1 u j) • (coeff i u * p.2) =
    ∑ p ∈ (ℛ ℂ h).index, ∑ u, (act p.2 i u) • (p.1 * coeff u j)

/-- The dual operators encode the whole coaction, since linear functionals separate points. -/
def centerOperators (V : CenterRep H) :
    H ⊕ (H →ₗ[ℂ] ℂ) → Matrix (Fin V.dim) (Fin V.dim) ℂ :=
  Sum.elim V.act (fun f i j => f (V.coeff i j))

/-- The coproduct gives the action of H on a tensor product. -/
def tensorOperators (V W : HRep H) (h : H) :
    Matrix (Fin V.dim × Fin W.dim) (Fin V.dim × Fin W.dim) ℂ :=
  ∑ p ∈ (ℛ ℂ h).index, Matrix.kronecker (V.act p.1) (W.act p.2)

variable {J I K : Type} [Fintype I] [Fintype K]

/-- Simplicity means that the matrices have no proper nonzero common invariant subspace. -/
def simpleOperators (A : J → Matrix I I ℂ) : Prop :=
  Nonempty I ∧ ∀ U : Submodule ℂ (I → ℂ),
    (∀ s v, v ∈ U → A s *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤

/-- Ordinary H-linear maps, or maps intertwining both action and coaction
when the family consists of the operators of a center representation. -/
def intertwiners (A : J → Matrix I I ℂ) (B : J → Matrix K K ℂ) :
    Submodule ℂ (Matrix K I ℂ) where
  carrier := {T | ∀ s, B s * T = T * A s}
  zero_mem' := by simp
  add_mem' ha hb s := by simp only [Matrix.mul_add, Matrix.add_mul, ha s, hb s]
  smul_mem' r _ ha s := by simp only [Matrix.mul_smul, Matrix.smul_mul, ha s]

/-- Invertible intertwiner, in possibly different coordinate spaces. -/
def isoOperators [DecidableEq I] [DecidableEq K]
    (A : J → Matrix I I ℂ) (B : J → Matrix K K ℂ) : Prop :=
  ∃ (T : Matrix K I ℂ) (S : Matrix I K ℂ),
    T ∈ intertwiners A B ∧ S * T = 1 ∧ T * S = 1

/-- Each isomorphism class of simples occurs once. -/
def completeFamily {O : Type} (simple : O → Prop) (iso : O → O → Prop)
    {r : ℕ} (F : Fin r → O) : Prop :=
  (∀ i, simple (F i)) ∧ (∀ V, simple V → ∃! i, iso V (F i))

/-- The second question. In finite dimension the Drinfeld center of Rep(H)
is the category of Yetter–Drinfeld modules. Under this identification the
forgetful functor forgets the coaction, and its adjunction computes the entries
of the induction matrix by ordinary intertwiner dimensions. -/
def hopfMultiplicityQuestion : Prop :=
  ∀ (H : Type) [NormedRing H] [StarRing H] [CompleteSpace H] [CStarRing H]
    [HopfAlgebra ℂ H] [StarModule ℂ H] [FiniteDimensional ℂ H],
    (∀ (z : ℂ) (h : H), ‖z • h‖ ≤ ‖z‖ * ‖h‖) →
    (∀ h : H, Coalgebra.comul (R := ℂ) (star h) = star (Coalgebra.comul (R := ℂ) h)) →
    (∀ h : H, Coalgebra.counit (R := ℂ) (star h) = star (Coalgebra.counit (R := ℂ) h)) →
    ∀ (r s : ℕ) (V : Fin r → HRep H) (Z : Fin s → CenterRep H),
      completeFamily (fun T => simpleOperators T.act) (fun T U => isoOperators T.act U.act) V →
      completeFamily (fun T => simpleOperators (centerOperators T))
        (fun T U => isoOperators (centerOperators T) (centerOperators U)) Z →
      ∀ (k : Fin r) (a : ℕ), 0 < a →
        Nat.card {p : Fin r × Fin r //
          Module.finrank ℂ (intertwiners (V k).act (tensorOperators (V p.1) (V p.2))) = a} =
        Nat.card {l : Fin s // Module.finrank ℂ (intertwiners (V k).act (Z l).act) = a}

end

end MO328391Hopf
