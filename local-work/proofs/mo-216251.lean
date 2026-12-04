import OMAStatements.S_mo_216251

-- Credit: @saphitv
open OMA.S_mo_216251

private theorem eval_affine {m : ℕ} (t : AddTerm m) (x : Fin m → ℤ) :
    t.eval x = t.constant + ∑ j, t.coeffs j * x j := by
  induction t with
  | atom i => simp [AddTerm.eval, AddTerm.constant, AddTerm.coeffs, ite_mul]
  | integer z => simp [AddTerm.eval, AddTerm.constant, AddTerm.coeffs]
  | plus f g hf hg =>
    simp only [AddTerm.eval, AddTerm.constant, AddTerm.coeffs, hf, hg, add_mul,
      Finset.sum_add_distrib]
    abel

theorem OMA.solution : type_of% @OMA.S_mo_216251.main := by
  intro n m s _ F G
  refine ⟨fun i => (F i).constant, fun i => (G i).constant,
    fun i j => (F i).coeffs j, fun i j => (G i).coeffs j, ?_⟩
  simp [eval_affine]
