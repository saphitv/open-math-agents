import OMAStatements.S_mo_316985

namespace SymmetricUnitaryWeights

open OMA.S_mo_316985 Matrix
open scoped BigOperators ComplexConjugate

variable {n : ℕ} {I : Type*} [Fintype I] (U : I → SquareMatrix n)
  (unit : ∀ k, U k ∈ Matrix.unitaryGroup (Fin n) ℂ)
  (spanU : ∀ A : SquareMatrix n, A.IsSymm ↔ A ∈ Submodule.span ℂ (Set.range U))
  (orth : ∀ i j, i ≠ j → Matrix.trace (U i * (U j).conjTranspose) = 0)

include unit orth in
theorem reconstruct {A : SquareMatrix n} (hA : A ∈ Submodule.span ℂ (Set.range U)) :
    (n : ℂ) • A = ∑ k, (A * (U k).conjTranspose).trace • U k := by
  classical
  induction hA using Submodule.span_induction with
  | mem A h =>
    obtain ⟨i,rfl⟩ := h
    rw [Finset.sum_eq_single i]
    · have h : U i * (U i).conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp (unit i)
      simp [h]
    · intro j _ hji
      simp [orth i j hji.symm]
    · simp
  | zero => simp
  | add x y _ _ hx hy =>
    rw [smul_add, hx, hy, ← Finset.sum_add_distrib]
    simp [add_mul, add_smul]
  | smul c x _ hx =>
    rw [smul_comm (n : ℂ) c, hx, Finset.smul_sum]
    simp [smul_smul]

include unit spanU orth in
theorem off_diagonal (a b : Fin n) (hab : a ≠ b) :
    2 * (∑ k, Complex.normSq (U k a b)) = n := by
  classical
  let A : SquareMatrix n := Matrix.single a b 1 + Matrix.single b a 1
  have sym : A.IsSymm := by
    change A.transpose = A
    simp [A, Matrix.transpose_add, add_comm]
  have entry := congrArg (fun M : SquareMatrix n => M a b)
    (reconstruct U unit orth ((spanU A).mp sym))
  have htr (k : I) : (A * (U k).conjTranspose).trace = 2 * conj (U k a b) := by
    have hk := (spanU (U k)).mpr (Submodule.subset_span (Set.mem_range_self k))
    have swap : U k b a = U k a b := congrArg (fun M : SquareMatrix n => M a b) hk
    simp [A, add_mul, Matrix.trace_single_mul, swap, two_mul]
  have Aab : A a b = 1 := by simp [A, Matrix.single, hab.symm]
  simp only [Matrix.smul_apply, smul_eq_mul, Aab, mul_one, Matrix.sum_apply, htr] at entry
  have val (z : ℂ) : 2 * conj z * z = 2 * (Complex.normSq z : ℂ) := by
    rw [mul_assoc, mul_comm (conj z) z, Complex.mul_conj]
  simp_rw [val] at entry
  rw [← Finset.mul_sum] at entry
  exact_mod_cast entry.symm

omit [Fintype I] in
include unit in
theorem row_sum (k : I) (a : Fin n) : ∑ j, Complex.normSq (U k a j) = 1 := by
  have eqn : U k * (U k).conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp (unit k)
  have entry := congrArg (fun M : SquareMatrix n => M a a) eqn
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Complex.star_def, Complex.mul_conj] at entry
  exact_mod_cast entry

include unit spanU orth in
theorem exceptional_rows (r : ℕ) (hn : n = 2*r+1) (a : Fin n) (B : Finset I)
    (outside : ∀ k ∉ B, ∀ j, Complex.normSq (U k a j) = 0 ∨ Complex.normSq (U k a j) = 1) :
    r ≤ B.card := by
  classical
  let w := fun (k : I) (j : Fin n) => Complex.normSq (U k a j)
  have half (j : Fin n) (hj : j ≠ a) : 1/2 ≤ ∑ k ∈ B, w k j := by
    let M := Bᶜ.filter fun k => w k j = 1
    have good : ∑ k ∈ Bᶜ, w k j = (M.card : ℝ) := by
      calc
        _ = ∑ k ∈ Bᶜ, (if w k j = 1 then (1:ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro k hk
          rcases outside k (Finset.mem_compl.mp hk) j with h | h
          · change w k j = 0 at h
            simp [h]
          · change w k j = 1 at h
            simp [h]
        _ = _ := by simp [M]
    have all := off_diagonal U unit spanU orth a j hj.symm
    change 2 * (∑ k, w k j) = n at all
    rw [← Finset.sum_add_sum_compl B, good, hn] at all
    push_cast at all
    have nonneg : 0 ≤ ∑ k ∈ B, w k j := Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
    have lt : (M.card : ℝ) < (r:ℝ) + 1 := by linarith
    have ltNat : M.card < r+1 := by exact_mod_cast lt
    have le : M.card ≤ r := by omega
    have castLe : (M.card : ℝ) ≤ r := by exact_mod_cast le
    linarith
  let J := Finset.univ.erase a
  have cardJ : J.card = 2*r := by simp [J,hn]
  have rows : (r:ℝ) ≤ B.card := calc
    _ = ∑ _j ∈ J, (1/2 : ℝ) := by simp [cardJ]; ring
    _ ≤ ∑ j ∈ J, ∑ k ∈ B, w k j :=
      Finset.sum_le_sum fun j hj => half j (Finset.mem_erase.mp hj).1
    _ ≤ ∑ j, ∑ k ∈ B, w k j := Finset.sum_le_univ_sum_of_nonneg
      (fun j => Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _)
    _ = _ := by rw [Finset.sum_comm]; simp [w,row_sum U unit]
  exact_mod_cast rows

include unit spanU orth in
theorem mixedRows (r : ℕ) (hn : n = 2*r+1) (a : Fin n) :
    r ≤ (Finset.univ.filter fun k => ∃ j, 0 < ‖U k a j‖ ∧ ‖U k a j‖ < 1).card := by
  classical
  apply exceptional_rows U unit spanU orth r hn a
  intro k hk j
  have le : Complex.normSq (U k a j) ≤ 1 := calc
    _ ≤ ∑ l, Complex.normSq (U k a l) := Finset.single_le_sum
          (fun l _ => Complex.normSq_nonneg (U k a l)) (Finset.mem_univ j)
    _ = 1 := row_sum U unit k a
  by_contra! h
  have hpos := Complex.normSq_nonneg (U k a j)
  rw [Complex.normSq_eq_norm_sq] at le h hpos
  apply hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨j, norm_pos_iff.mpr (fun he => h.1 (by simp [he])), ?_⟩
  by_contra! bad
  have bound := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) bad
  have strict := lt_of_le_of_ne le h.2
  nlinarith

include unit orth in
theorem independent (hn : 0 < n) : LinearIndependent ℂ U := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c h i
  have h' := congrArg (fun A : SquareMatrix n => (A * (U i).conjTranspose).trace) h
  simp only [Finset.sum_mul, Matrix.trace_sum, Algebra.smul_mul_assoc, Matrix.trace_smul,
    zero_mul, Matrix.trace_zero, smul_eq_mul] at h'
  rw [Finset.sum_eq_single i] at h'
  · have hu : U i * (U i).conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp (unit i)
    simpa [hu, Nat.ne_of_gt hn] using h'
  · intro j _ hj
    simp [orth j i hj]
  · simp

include unit orth in
theorem span_iff (hn : 0 < n) (card : Fintype.card I = (n+1).choose 2)
    (sym : ∀ k, (U k).IsSymm) (A : SquareMatrix n) :
    A.IsSymm ↔ A ∈ Submodule.span ℂ (Set.range U) := by
  classical
  let J : (Sym2 (Fin n) → ℂ) →ₗ[ℂ] SquareMatrix n :=
    { toFun := fun f i j => f (Sym2.mk i j)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let P := fun (M : SquareMatrix n) (h : M.IsSymm) =>
    Sym2.lift ⟨fun i j => M i j, fun i j => h.apply j i⟩
  let V := fun k => P (U k) (sym k)
  have hcomp : J ∘ V = U := rfl
  have ind : LinearIndependent ℂ V := LinearIndependent.of_comp J (hcomp ▸ independent U unit orth hn)
  have top := ind.span_eq_top_of_card_eq_finrank' (by simp [card, Sym2.card])
  have image : Submodule.map J (Submodule.span ℂ (Set.range V)) = Submodule.span ℂ (Set.range U) := by
    rw [Submodule.map_span, ← Set.range_comp, hcomp]
  rw [top] at image
  rw [← image]
  constructor
  · intro h
    exact ⟨P A h, trivial, rfl⟩
  · rintro ⟨f,_,rfl⟩
    ext i j
    exact congrArg f Sym2.eq_swap

end SymmetricUnitaryWeights

#print axioms SymmetricUnitaryWeights.off_diagonal
#print axioms SymmetricUnitaryWeights.row_sum
#print axioms SymmetricUnitaryWeights.exceptional_rows
#print axioms SymmetricUnitaryWeights.mixedRows
#print axioms SymmetricUnitaryWeights.span_iff

namespace SymmetricUnitaryWeights.Three

open OMA.S_mo_316985 Matrix
open scoped BigOperators ComplexConjugate

-- Girard et al., "On the mixed-unitary rank of quantum channels", Theorem 23.
noncomputable def alpha : ℂ := ⟨3/8, Real.sqrt 15 / 8⟩
noncomputable def omega3 : ℂ := ⟨-1/2, Real.sqrt 3 / 2⟩
noncomputable def family : Fin 6 → SquareMatrix 3 :=
  ![!![1,0,0; 0,omega3,0; 0,0,conj omega3],
    !![1,0,0; 0,conj omega3,0; 0,0,omega3],
    !![1/2,-alpha,-alpha; -alpha,1/2,-alpha; -alpha,-alpha,1/2],
    !![1/2,alpha,-alpha; alpha,1/2,alpha; -alpha,alpha,1/2],
    !![1/2,alpha,alpha; alpha,1/2,-alpha; alpha,-alpha,1/2],
    !![1/2,-alpha,alpha; -alpha,1/2,alpha; alpha,alpha,1/2]]

local macro "coordinates" : tactic =>
  `(tactic| (apply Complex.ext <;>
    norm_num [family, alpha, omega3, Matrix.mul_apply, Matrix.trace, Fin.sum_univ_succ,
      Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Complex.star_def, Complex.mul_re,
      Complex.mul_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im] <;>
    ring_nf <;> norm_num [Real.sq_sqrt]))

set_option maxHeartbeats 4000000 in
theorem unitary (k : Fin 6) : family k ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change family k * (family k).conjTranspose = 1
  ext a b : 1
  fin_cases k <;> fin_cases a <;> fin_cases b <;> coordinates

theorem symmetric (k : Fin 6) : (family k).IsSymm := by
  ext a b : 1
  fin_cases k <;> fin_cases a <;> fin_cases b <;> rfl

set_option maxHeartbeats 4000000 in
theorem orthogonal (k l : Fin 6) (hne : k ≠ l) :
    Matrix.trace (family k * (family l).conjTranspose) = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]
  fin_cases k <;> fin_cases l <;> first | exact (hne rfl).elim | coordinates

theorem basis_three :
    ∃ U : Fin ((3 + 1).choose 2) → SquareMatrix 3,
      (∀ i, U i ∈ Matrix.unitaryGroup (Fin 3) ℂ) ∧
      LinearIndependent ℂ U ∧
      (∀ A : SquareMatrix 3, A.IsSymm ↔ A ∈ Submodule.span ℂ (Set.range U)) ∧
      ∀ i j, i ≠ j → Matrix.trace (U i * (U j).conjTranspose) = 0 := by
  exact ⟨family, unitary, independent family unitary orthogonal (by decide),
    span_iff family unitary orthogonal (by decide) (by decide) symmetric, orthogonal⟩

end SymmetricUnitaryWeights.Three
#print axioms SymmetricUnitaryWeights.Three.basis_three
