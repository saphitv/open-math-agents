import OMAStatements.S_mo_415442
namespace BraidTwoProbe
variable {K : Type*} [Field K]
abbrev M (K : Type*) := Matrix (Fin 2) (Fin 2) K

theorem two (A B C : M K) (ab : Commute A B) (ac : Commute A C) :
    (∀ X : M K, Commute A X) ∨ Commute B C := by
  by_cases sc : A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 0 0 = A 1 1
  · left
    intro X
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,sc.1, sc.2.1, sc.2.2, mul_comm]
  right
  have eqs (X : M K) (h : Commute A X) (i j : Fin 2) := congrArg (fun Y : M K => Y i j) h.eq
  have h₁ := eqs B ab 0 0
  have h₂ := eqs B ab 0 1
  have h₃ := eqs B ab 1 0
  have h₄ := eqs C ac 0 0
  have h₅ := eqs C ac 0 1
  have h₆ := eqs C ac 1 0
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢ <;>
    grind
end BraidTwoProbe
