import Mathlib

namespace VdmParity

def rootDiff {R : Type*} [AddGroup R] {n : ℕ} (x : Fin n → R) (j i : Fin n) : R :=
  x i - (if hi : i.val = 0 then x j else x ⟨i.val - 1, by omega⟩)

noncomputable def weight {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) (j : Fin n) : R :=
  (Matrix.vandermonde (rootDiff x j)).det

private def source {n : ℕ} (j i : Fin n) : Fin n :=
  ⟨if i.val = 0 then j.val else i.val - 1, by split <;> omega⟩

private theorem rootDiff_source {R : Type*} [AddGroup R] {n : ℕ} (x : Fin n → R) (j i : Fin n) :
    rootDiff x j i = x i - x (source j i) := by
  by_cases h : i.val = 0 <;> simp [rootDiff, source, h]

private def prefixMap {n : ℕ} (l : ℕ) (hl : l ≤ n) (i : Fin n) : Fin n :=
  ⟨if i.val < l then l - 1 - i.val else i.val, by split <;> omega⟩

private theorem prefix_invol {n l : ℕ} (hl : l ≤ n) (i : Fin n) :
    prefixMap l hl (prefixMap l hl i) = i := by
  apply Fin.ext
  simp only [prefixMap]
  split_ifs <;> omega

private def prefixRev {n : ℕ} (l : ℕ) (hl : l ≤ n) : Equiv.Perm (Fin n) where
  toFun := prefixMap l hl
  invFun := prefixMap l hl
  left_inv := prefix_invol hl
  right_inv := prefix_invol hl

private theorem prefix_square {n l : ℕ} (hl : l ≤ n) :
    prefixRev l hl * prefixRev l hl = 1 := by
  apply Equiv.ext
  intro i
  exact prefix_invol hl i

private theorem prefix_ne_one {n l : ℕ} (hl : l ≤ n) (h2 : 2 ≤ l) : prefixRev l hl ≠ 1 := by
  intro h
  let z : Fin n := ⟨0, by omega⟩
  have hz := congrArg (fun e : Equiv.Perm (Fin n) => (e z).val) h
  change (if 0 < l then l - 1 - 0 else 0) = 0 at hz
  split_ifs at hz <;> omega

private def pathEdgeMap {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then 0 else n - i.val, by split <;> omega⟩

private theorem pathEdge_invol {n : ℕ} (i : Fin n) : pathEdgeMap (pathEdgeMap i) = i := by
  apply Fin.ext
  simp only [pathEdgeMap]
  split_ifs <;> omega

private def pathEdgeRev (n : ℕ) : Equiv.Perm (Fin n) where
  toFun := pathEdgeMap
  invFun := pathEdgeMap
  left_inv := pathEdge_invol
  right_inv := pathEdge_invol

private theorem weight_permuted {R : Type*} [CommRing R] [CharP R 2] {n : ℕ}
    (x y : Fin n → R) (j : Fin n) (e : Equiv.Perm (Fin n))
    (h : ∀ i, rootDiff y j i = rootDiff x j (e i)) : weight y j = weight x j := by
  have hm : Matrix.vandermonde (rootDiff y j) =
      (Matrix.vandermonde (rootDiff x j)).submatrix e id := by
    ext i k
    simp [h]
  unfold weight
  rw [hm, Matrix.det_permute]
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with hs | hs <;> simp [hs, CharTwo.neg_eq]

private theorem weight_path {R : Type*} [CommRing R] [CharP R 2] {n : ℕ} (j : Fin n)
    (hj : j.val = 0) (x : Fin n → R) :
    weight (x ∘ prefixRev n (le_refl n)) j = weight x j := by
  apply weight_permuted _ _ _ (pathEdgeRev n)
  intro i
  by_cases hi : i.val = 0
  · have hij : i = j := Fin.ext (hi.trans hj.symm)
    have he : pathEdgeRev n i = i := by
      apply Fin.ext
      simp [pathEdgeRev, pathEdgeMap, hi]
    rw [he]
    simp [rootDiff, hi, ← hij]
  · have h₁ : prefixRev n (le_refl n) i = source j (pathEdgeRev n i) := by
      apply Fin.ext
      simp only [prefixRev, prefixMap, pathEdgeRev, pathEdgeMap, source, Equiv.coe_fn_mk]
      split_ifs <;> omega
    have h₂ : prefixRev n (le_refl n) (source j i) = pathEdgeRev n i := by
      apply Fin.ext
      simp only [prefixRev, prefixMap, pathEdgeRev, pathEdgeMap, source, Equiv.coe_fn_mk]
      split_ifs <;> omega
    simp only [rootDiff_source, Function.comp_apply, h₁, h₂, CharTwo.sub_eq_add]
    exact add_comm _ _

private theorem weight_prefix {R : Type*} [CommRing R] [CharP R 2] {n : ℕ} (j : Fin n)
    (hj : 2 ≤ j.val) (x : Fin n → R) :
    weight (x ∘ prefixRev j.val j.isLt.le) j = weight x j := by
  apply weight_permuted _ _ _ (prefixRev (j.val + 1) j.isLt)
  intro i
  by_cases hi : i.val ≤ j.val
  · have h₁ : prefixRev j.val j.isLt.le i = source j (prefixRev (j.val+1) j.isLt i) := by
      apply Fin.ext
      simp only [prefixRev, prefixMap, source, Equiv.coe_fn_mk]
      split_ifs <;> omega
    have h₂ : prefixRev j.val j.isLt.le (source j i) = prefixRev (j.val+1) j.isLt i := by
      apply Fin.ext
      simp only [prefixRev, prefixMap, source, Equiv.coe_fn_mk]
      split_ifs <;> omega
    simp only [rootDiff_source, Function.comp_apply, h₁, h₂, CharTwo.sub_eq_add]
    exact add_comm _ _
  · have h₁ : prefixRev j.val j.isLt.le i = prefixRev (j.val+1) j.isLt i := by
      apply Fin.ext
      simp only [prefixRev, prefixMap, Equiv.coe_fn_mk]
      split_ifs <;> omega
    have h₂ : prefixRev j.val j.isLt.le (source j i) = source j (prefixRev (j.val+1) j.isLt i) := by
      apply Fin.ext
      simp only [prefixRev, prefixMap, source, Equiv.coe_fn_mk]
      split_ifs <;> omega
    simp only [rootDiff_source, Function.comp_apply, h₁, h₂]

private theorem weight_one {R : Type*} [CommRing R] [CharP R 2] {n : ℕ} (j : Fin n)
    (hj : j.val = 1) (x : Fin n → R) : weight x j = 0 := by
  let z : Fin n := ⟨0, by omega⟩
  have hne : z ≠ j := by
    intro h
    have := congrArg Fin.val h
    dsimp [z] at this
    omega
  apply Matrix.det_zero_of_row_eq hne
  funext k
  simp only [Matrix.vandermonde_apply]
  congr 1
  have hsz : source j z = j := by apply Fin.ext; simp [source, z]
  have hsj : source j j = z := by apply Fin.ext; simp [source, z, hj]
  simp only [rootDiff_source, hsz, hsj, CharTwo.sub_eq_add]
  exact add_comm _ _

theorem weight_symmetry {R : Type*} [CommRing R] [CharP R 2] {n : ℕ}
    (hn : 2 ≤ n) (j : Fin n) :
    (∀ x : Fin n → R, weight x j = 0) ∨
      ∃ τ : Equiv.Perm (Fin n), τ ≠ 1 ∧ τ * τ = 1 ∧
        ∀ x : Fin n → R, weight (x ∘ τ) j = weight x j := by
  by_cases hj : j.val = 0
  · exact Or.inr ⟨_, prefix_ne_one (le_refl n) hn, prefix_square _, weight_path j hj⟩
  by_cases h1 : j.val = 1
  · exact Or.inl (weight_one j h1)
  have hj2 : 2 ≤ j.val := by omega
  exact Or.inr ⟨_, prefix_ne_one j.isLt.le hj2, prefix_square _, weight_prefix j hj2⟩

end VdmParity
