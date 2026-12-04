import OMAStatements.S_mo_121010

namespace ExponentialRecurrence

open Function

variable {f : ℝ → ℝ} (step : ∀ x : ℝ, 0 ≤ x → f (x + 1) = Real.exp (f x))
include step

theorem shift (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    f (x + n) = Real.exp^[n] (f x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, step _ (by positivity), ih, iterate_succ_apply']

private theorem seed (x : ℝ) (hx : 3 ≤ x) : 2 ≤ f x := by
  let u := x - 3
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have h₁ : 0 < f (u + 1) := by rw [step _ hu]; exact Real.exp_pos _
  have h₂ := Real.add_one_le_exp (f (u + 1))
  rw [← step _ (by linarith : 0 ≤ u + 1)] at h₂
  have h₃ := Real.add_one_le_exp (f (u + 1 + 1))
  rw [← step _ (by linarith : 0 ≤ u + 1 + 1)] at h₃
  have e : u + 1 + 1 + 1 = x := by dsimp [u]; ring
  rw [e] at h₃
  linarith

private theorem rise (x : ℝ) (hx : 3 ≤ x) (n : ℕ) :
    2 + 2 * (n : ℝ) ≤ f (x + n) := by
  induction n with
  | zero => simpa using seed step x hx
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, step _ (by positivity)]
    let y := f (x + n)
    have hy : 2 ≤ y := by dsimp [y]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have h₁ := Real.add_one_le_exp (y - 1)
    have h₂ := Real.add_one_le_exp (1 : ℝ)
    have h₃ := mul_le_mul (by linarith : y ≤ Real.exp (y - 1))
      (by linarith : (2 : ℝ) ≤ Real.exp 1) (by norm_num : (0 : ℝ) ≤ 2) (Real.exp_pos _).le
    rw [← Real.exp_add, sub_add_cancel] at h₃
    change 2 + 2 * ((n : ℝ) + 1) ≤ Real.exp y
    change 2 + 2 * (n : ℝ) ≤ y at ih
    linarith

theorem dominates (k : ℕ) (t : ℝ) (ht : 2 * (k : ℝ) + 8 ≤ t) :
    Real.exp^[k] t < f t := by
  let n := ⌊t - k - 3⌋₊
  let x := t - k - n
  have hlo : (n : ℝ) ≤ t - k - 3 := Nat.floor_le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hhi : t - k - 3 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hx : 3 ≤ x := by dsimp [x]; linarith
  have h := rise step x hx n
  have hlt : t < f (x + n) := by linarith
  have heq : x + n + k = t := by dsimp [x]; ring
  rw [← heq, shift step (x + n) (by positivity) k]
  rw [heq]
  exact (Real.exp_strictMono.iterate k) hlt

theorem growth_clause (k : ℕ) : ∀ᶠ t in Filter.atTop, Real.exp^[k] t < f t :=
  Filter.eventually_atTop.2 ⟨_, fun t ht => dominates step k t ht⟩

end ExponentialRecurrence

#print axioms ExponentialRecurrence.growth_clause

namespace ExponentialRecurrence

open OMA.S_mo_121010

variable {D : ∀ n : ℕ, Set (Set (Fin n → ℝ))} {f : ℝ → ℝ}

theorem definableRange (hD : IsExpansionOfRealField D)
    (hg : {x : Fin 2 → ℝ | f (x 0) = x 1} ∈ D 2) :
    {t : Fin 1 → ℝ | t 0 ∈ Set.range f} ∈ D 1 := by
  obtain ⟨_, hcompl, hunion, _, htail, hproj, hdiag, _⟩ := hD
  let S := {x : Fin 3 → ℝ | f (x 1) = x 2}
  let T := {x : Fin 3 → ℝ | x 0 = x 2}
  have hS : S ∈ D 3 := htail 2 _ hg
  have hT : T ∈ D 3 := hdiag 3 0 2
  have hI : S ∩ T ∈ D 3 := by
    simpa using hcompl 3 _ (hunion 3 _ (hcompl 3 _ hS) _ (hcompl 3 _ hT))
  have proj := hproj 1 _ (hproj 2 _ hI)
  convert proj using 1
  ext z
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨![z 0, a], ⟨![z 0, a, z 0], ⟨ha, rfl⟩, ?_⟩, ?_⟩ <;>
      funext i <;> fin_cases i <;> rfl
  · rintro ⟨_, ⟨v, ⟨h₁, h₂⟩, rfl⟩, rfl⟩
    exact ⟨v 1, h₁.trans h₂.symm⟩

theorem finite_of_countable (ho : IsOMinimal D) {A : Set ℝ}
    (hA : {t : Fin 1 → ℝ | t 0 ∈ A} ∈ D 1) (hc : A.Countable) : A.Finite := by
  obtain ⟨s, I, heq⟩ := ho _ hA
  change A = _ at heq
  let U : Set ℝ := ⋃ p ∈ I, {t : ℝ | p.1 < (t : EReal) ∧ (t : EReal) < p.2}
  have hoU : IsOpen U := isOpen_iUnion fun p => isOpen_iUnion fun _ =>
    isOpen_Ioo.preimage continuous_coe_real_ereal
  have hU : U ⊆ A := by rw [heq]; exact Set.subset_union_right
  have hE := interior_maximal hU hoU
  rw [interior_eq_empty_iff_dense_compl.mpr (hc.dense_compl ℝ)] at hE
  change A = (s : Set ℝ) ∪ U at heq
  rw [Set.subset_empty_iff.mp hE, Set.union_empty] at heq
  exact heq ▸ s.finite_toSet

theorem uncountable_range (hD : IsExpansionOfRealField D) (ho : IsOMinimal D)
    (hg : {x : Fin 2 → ℝ | f (x 0) = x 1} ∈ D 2)
    (step : ∀ x : ℝ, 0 ≤ x → f (x + 1) = Real.exp (f x)) :
    ¬ (Set.range f).Countable := by
  intro hc
  obtain ⟨B, hB⟩ := (finite_of_countable ho (definableRange hD hg) hc).bddAbove
  let t := max B 8
  have h := dominates step 0 t (by simp [t])
  simp only [Function.iterate_zero, id_eq] at h
  exact (not_lt_of_ge (le_trans (hB (Set.mem_range_self t)) (le_max_left B 8))) h

noncomputable def staircase (t : ℝ) : ℝ := Real.exp^[⌊t⌋₊] 1

theorem staircase_obstruction (hD : IsExpansionOfRealField D) (ho : IsOMinimal D) :
    {x : Fin 2 → ℝ | staircase (x 0) = x 1} ∉ D 2 := by
  intro hg
  apply uncountable_range hD ho hg
  · intro x hx
    simp [staircase, Nat.floor_add_one hx, Function.iterate_succ_apply']
  · apply (Set.countable_range (fun n : ℕ => Real.exp^[n] 1)).mono
    rintro _ ⟨x, rfl⟩
    exact ⟨⌊x⌋₊, rfl⟩

end ExponentialRecurrence

#print axioms ExponentialRecurrence.staircase_obstruction
