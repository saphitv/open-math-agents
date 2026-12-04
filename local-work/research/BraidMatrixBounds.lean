import OMAStatements.S_mo_415442

namespace BraidMatrixBounds
open OMA.S_mo_415442
open Equiv Equiv.Perm

abbrev gen {n : ℕ} (i : Generator n) : BraidGroup n := PresentedGroup.of i

theorem far {n : ℕ} (i j : Generator n) (h : i.val + 2 ≤ j.val) :
    Commute (gen i) (gen j) :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem ⟨i,j,Or.inl ⟨h,rfl⟩⟩

theorem neighbor {n : ℕ} (i j : Generator n) (h : i.val + 1 = j.val) :
    gen i * gen j * gen i = gen j * gen i * gen j :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem ⟨i,j,Or.inr ⟨h,rfl⟩⟩

def swapGen {n : ℕ} (i : Generator n) : Equiv.Perm ℕ := Equiv.swap i.val (i.val+1)

def permute (n : ℕ) : BraidGroup n →* Equiv.Perm ℕ := by
  apply PresentedGroup.toGroup (f := swapGen)
  rintro _ ⟨i,j,⟨h,rfl⟩ | ⟨h,rfl⟩⟩ <;> simp only [map_mul, map_inv, FreeGroup.lift_apply_of,
    mul_inv_eq_one]
  · apply (disjoint_swap_swap (by simp; omega : [i.val,i.val+1,j.val,j.val+1].Nodup)).commute.eq
  · simp only [swapGen, ← h]
    ext a
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    split_ifs <;> omega

theorem generators_differ {n : ℕ} (i j : Generator n) (h : i.val+1 = j.val) :
    gen i ≠ gen j := by
  intro e
  have e' : swapGen i = swapGen j := congrArg (permute n) e
  have he := Equiv.congr_fun e' i.val
  simp only [swapGen, Equiv.swap_apply_left, Equiv.swap_apply_def] at he
  split_ifs at he <;> omega

variable {G : Type*} [Group G]

def indexed {n : ℕ} (ρ : BraidGroup n →* G) (i : ℕ) : G :=
  if hi : i < n-1 then ρ (gen ⟨i,hi⟩) else 1

theorem distant {n} (ρ : BraidGroup n →* G) {i j : ℕ} (h : i+2 ≤ j) (hj : j < n-1) :
    Commute (indexed ρ i) (indexed ρ j) := by
  simpa [indexed, hj, show i < n-1 by omega] using
    (far (n := n) ⟨i,by omega⟩ ⟨j,hj⟩ h).map ρ

theorem adjacent {n} (ρ : BraidGroup n →* G) {i : ℕ} (h : i+1 < n-1) :
    indexed ρ i * indexed ρ (i+1) * indexed ρ i =
      indexed ρ (i+1) * indexed ρ i * indexed ρ (i+1) := by
  simpa [indexed,h,show i < n-1 by omega] using
    congrArg ρ (neighbor (n := n) ⟨i,by omega⟩ ⟨i+1,h⟩ rfl)

private theorem braid_cancel {a b : G} (h : a*b*a=b*a*b) (c : Commute a b) : a=b := by
  rw [c.eq] at h
  exact mul_left_cancel h

theorem collapse {n} (ρ : BraidGroup n →* G) {i : ℕ} (hi : i+1 < n-1)
    (hc : Commute (indexed ρ i) (indexed ρ (i+1))) :
    ∀ j < n-1, indexed ρ j = indexed ρ 0 := by
  let a := indexed ρ
  have slide (k : ℕ) (hk : k+2 < n-1) : (a k = a (k+1)) ↔ (a (k+1) = a (k+2)) := by
    have d := distant ρ (i := k) (j := k+2) le_rfl hk
    change Commute (a k) (a (k+2)) at d
    constructor
    · intro e
      rw [e] at d
      exact braid_cancel (adjacent ρ hk) d
    · intro e
      rw [← e] at d
      exact braid_cancel (adjacent ρ (by omega)) d
  have equiv0 (k : ℕ) (hk : k+1 < n-1) : (a k = a (k+1)) ↔ (a 0 = a 1) := by
    induction k with
    | zero => rfl
    | succ k ih => exact (slide k hk).symm.trans (ih (by omega))
  have first := (equiv0 i hi).mp (braid_cancel (adjacent ρ hi) hc)
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih => exact ((equiv0 j hj).mpr first).symm.trans (ih (by omega))

theorem cyclic_of_collapse {n} (ρ : BraidGroup n →* G)
    (h : ∀ j < n-1, indexed ρ j = indexed ρ 0) :
    ∀ g, ρ g ∈ Subgroup.zpowers (indexed ρ 0) := by
  apply PresentedGroup.generated_by (artinRelators n) ((Subgroup.zpowers (indexed ρ 0)).comap ρ)
  intro i
  change ρ (gen i) ∈ Subgroup.zpowers _
  have e := h i.val i.isLt
  simp only [indexed, dif_pos i.isLt, Fin.eta] at e
  rw [e]
  exact Subgroup.mem_zpowers _


section Dimension
variable {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A] [Nontrivial A]
variable {n : ℕ} (ρ : BraidGroup n →* Aˣ)

/-- The identity followed by the first t generator images. The next generator distinguishes
the last of these matrices from the span of its predecessors. -/
theorem independent_prefix (no : ∀ i, i+1 < n-1 →
    ¬ Commute (indexed ρ i) (indexed ρ (i+1))) (t : ℕ) (ht : t < n-1) :
    LinearIndependent K (fun i : Fin (t+1) =>
      if i.val = 0 then (1:A) else (indexed ρ (i.val-1)).val) := by
  let v := fun i : ℕ => if i = 0 then (1:A) else (indexed ρ (i-1)).val
  change LinearIndependent K (fun i : Fin (t+1) => v i.val)
  induction t with
  | zero =>
    change LinearIndependent K (fun i : Fin 1 => v i.val)
    apply linearIndependent_unique_iff.mpr
    exact one_ne_zero
  | succ t ih =>
    apply linearIndependent_finSucc'.mpr
    refine ⟨ih (by omega),?_⟩
    let b := (indexed ρ (t+1)).val
    let C := Subalgebra.centralizer K ({b} : Set A)
    have hs : Submodule.span K (Set.range (fun i : Fin (t+1) => v i.val)) ≤ C.toSubmodule := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply (Subalgebra.mem_centralizer_iff K).mpr
      rintro _ rfl
      by_cases h : i.val = 0
      · simp [v,h]
      · have d := distant ρ (i := i.val-1) (j := t+1) (by omega) ht
        simpa only [v,if_neg h,b, Units.val_mul] using congrArg Units.val d.symm.eq
    intro h
    have mem : (indexed ρ t).val ∈ C := hs h
    have eqn := (Subalgebra.mem_centralizer_iff K).mp mem b rfl
    exact no t ht (Units.ext eqn.symm)

end Dimension

abbrev Mat (K : Type*) (m : ℕ) := Matrix (Fin m) (Fin m) K

theorem equal_of_dimension {K : Type*} [Field K] {n m : ℕ} (ρ : BraidGroup n →* (Mat K m)ˣ)
    (hn : 3 ≤ n) (bound : m*m < n-1) : ∀ j < n-1, indexed ρ j = indexed ρ 0 := by
  by_cases hm : m = 0
  · subst m
    exact fun _ _ => Subsingleton.elim _ _
  have : NeZero m := ⟨hm⟩
  by_contra none
  have noncomm (i : ℕ) (hi : i+1 < n-1) := fun hc => none (collapse ρ hi hc)
  have h := (independent_prefix (K := K) ρ noncomm (n-2) (by omega)).fintype_card_le_finrank
  simp only [Mat,Module.finrank_matrix, Fintype.card_fin,Module.finrank_self,mul_one] at h
  omega

def overRat (m : ℕ) : IntegralGL m →* (Mat ℚ m)ˣ :=
  Units.map (Int.castRingHom ℚ).mapMatrix.toMonoidHom

theorem overRat_injective (m : ℕ) : Function.Injective (overRat m) :=
  Units.map_injective (Matrix.map_injective (Int.cast_injective (α := ℚ)))

theorem integral_fixed_dimension {n m : ℕ} (ρ : BraidGroup n →* IntegralGL m)
    (hn : 3 ≤ n) (bound : m*m < n-1) : ∀ g, ρ g ∈ Subgroup.zpowers (indexed ρ 0) := by
  apply cyclic_of_collapse
  intro j hj
  apply overRat_injective m
  simpa [indexed,hj,show 0 < n-1 by omega] using
    equal_of_dimension ((overRat m).comp ρ) hn bound j hj

theorem faithful_dimension {n m : ℕ} (hn : 3 ≤ n) (ρ : BraidGroup n →* IntegralGL m)
    (faithful : Function.Injective ρ) : n-1 ≤ m*m := by
  by_contra! small
  have e := equal_of_dimension ((overRat m).comp ρ) hn small 1 (by omega)
  let a : Generator n := ⟨0,by omega⟩
  let b : Generator n := ⟨1,by omega⟩
  exact generators_differ a b rfl (faithful (overRat_injective m (by
    simpa [indexed,show 1 < n-1 by omega,show 0 < n-1 by omega,a,b] using e.symm)))

#print axioms integral_fixed_dimension
#print axioms faithful_dimension

theorem centralizer_two {K : Type*} [Field K] (A B C : Mat K 2) (ab : Commute A B) (ac : Commute A C) :
    (∀ X : Mat K 2, Commute A X) ∨ Commute B C := by
  by_cases sc : A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 0 0 = A 1 1
  · left
    intro X
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,sc.1, sc.2.1, sc.2.2] <;> ring
  right
  have eqs (X : Mat K 2) (h : Commute A X) (i j : Fin 2) := congrArg (fun Y : Mat K 2 => Y i j) h.eq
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

theorem degree_two_cyclic {K : Type*} [Field K] {n : ℕ}
    (ρ : BraidGroup n →* (Mat K 2)ˣ) (hn : 5 ≤ n) :
    ∀ g, ρ g ∈ Subgroup.zpowers (indexed ρ 0) := by
  apply cyclic_of_collapse
  let a := indexed ρ
  have h₂ := distant ρ (i := 0) (j := 2) (by decide) (by omega)
  have h₃ := distant ρ (i := 0) (j := 3) (by decide) (by omega)
  rcases centralizer_two (a 0).val (a 2).val (a 3).val (h₂.map (Units.coeHom _))
      (h₃.map (Units.coeHom _)) with h | h
  · exact collapse ρ (i := 0) (by omega) (Units.ext (h (a 1).val).eq)
  · exact collapse ρ (i := 2) (by omega) (Units.ext h.eq)

theorem integral_degree_two {n : ℕ} (ρ : BraidGroup n →* IntegralGL 2) (hn : 5 ≤ n) :
    ∀ g, ρ g ∈ Subgroup.zpowers (indexed ρ 0) := by
  intro g
  obtain ⟨k,hk⟩ := degree_two_cyclic ((overRat 2).comp ρ) hn g
  refine ⟨k,overRat_injective 2 ?_⟩
  simpa [indexed,show 0 < n-1 by omega] using hk

#print axioms integral_degree_two

def reduceMod (m q : ℕ) : IntegralGL m →* (Mat (ZMod q) m)ˣ :=
  Units.map (Int.castRingHom (ZMod q)).mapMatrix.toMonoidHom

theorem reduction_eq {m q : ℕ} (a b : IntegralGL m) :
    reduceMod m q a = reduceMod m q b ↔
    ∃ D : Mat ℤ m, a.val-b.val = (q : ℤ) • D := by
  constructor
  · intro h
    have div (i j : Fin m) : (q:ℤ) ∣ a.val i j - b.val i j :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
        (congrArg (fun U : (Mat (ZMod q) m)ˣ => U.val i j) h.symm)
    choose d hd using div
    exact ⟨d, Matrix.ext fun i j => hd i j⟩
  · rintro ⟨d,hd⟩
    apply Units.ext
    ext i j
    change (a.val i j : ZMod q) = (b.val i j : ZMod q)
    symm
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
    exact ⟨d i j,congrArg (fun X : Mat ℤ m => X i j) hd⟩

def EqualModulo {n m : ℕ} (ρ : BraidGroup n →* IntegralGL m) (q : ℕ) : Prop :=
  ∀ j < n-1, reduceMod m q (indexed ρ j) = reduceMod m q (indexed ρ 0)

theorem modulo_mul {n m q r : ℕ} (ρ : BraidGroup n →* IntegralGL m)
    (hn : 5 ≤ n) (hq : EqualModulo ρ q) (hr : EqualModulo ρ r) : EqualModulo ρ (q*r) := by
  let a := indexed ρ
  let A := (a 0).val
  let B := (a 2).val
  let C := (a 3).val
  obtain ⟨D,hD⟩ := (reduction_eq (a 2) (a 0)).mp (hq 2 (by omega))
  obtain ⟨E,hE⟩ := (reduction_eq (a 3) (a 0)).mp (hr 3 (by omega))
  change B-A = (q:ℤ) • D at hD
  change C-A = (r:ℤ) • E at hE
  have ab : A*B=B*A := ((distant ρ (i := 0) (j := 2) (by decide) (by omega)).map (Units.coeHom _)).eq
  have ac : A*C=C*A := ((distant ρ (i := 0) (j := 3) (by decide) (by omega)).map (Units.coeHom _)).eq
  have diff : B*C-C*B = ((q*r:ℕ):ℤ) • (D*E-E*D) := calc
    _ = (B-A)*(C-A)-(C-A)*(B-A) := by noncomm_ring [ab,ac]
    _ = _ := by rw [hD,hE]; simp only [smul_mul_assoc,mul_smul_comm,smul_smul,smul_sub,Nat.cast_mul, mul_comm (r:ℤ) q]
  let τ := (reduceMod m (q*r)).comp ρ
  have e := (reduction_eq (a 2 * a 3) (a 3 * a 2)).mpr ⟨_,diff⟩
  have hc : Commute (indexed τ 2) (indexed τ 3) := by
    simpa [Commute,SemiconjBy,τ,a,indexed,show 2 < n-1 by omega,show 3 < n-1 by omega] using e
  intro j hj
  simpa [τ,indexed,hj,show 0 < n-1 by omega] using collapse τ (i := 2) (by omega) hc j hj

theorem lift_modulo {n m q : ℕ} (ρ : BraidGroup n →* IntegralGL m) (hn : 5 ≤ n)
    (hq : 2 ≤ q) (h : EqualModulo ρ q) : ∀ j < n-1, indexed ρ j = indexed ρ 0 := by
  have powers (k : ℕ) : EqualModulo ρ (q^(k+1)) := by
    induction k with
    | zero => simpa using h
    | succ k ih => rw [pow_succ]; exact modulo_mul ρ hn ih h
  intro j hj
  apply Units.ext
  ext a b
  let v := (indexed ρ j).val a b - (indexed ρ 0).val a b
  suffices hv : v = 0 by exact sub_eq_zero.mp hv
  by_contra hne
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt v.natAbs (by omega : 1 < q)
  obtain ⟨D,hD⟩ := (reduction_eq _ _).mp (powers k j hj)
  have div : ((q^(k+1):ℕ):ℤ) ∣ v := ⟨D a b,congrArg (fun X : Mat ℤ m => X a b) hD⟩
  have le := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natAbs_dvd_natAbs.mpr div)
  simp only [Int.natAbs_natCast] at le
  have mono : q^k ≤ q^(k+1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

#print axioms lift_modulo
end BraidMatrixBounds
