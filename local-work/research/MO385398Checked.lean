import OMAStatements.S_mo_385398

/-!
# An integral formula and parity law for Fan Ge's determinant

For every odd dimension greater than one, the integer multiplying the Vandermonde
determinant is even. The coefficient is computed by a signed sum of integer
binomial determinants. In characteristic two, translate the starting point to
each vertex in turn. These translations have the same value. Reindex by the
position of the starting vertex in the permutation. Reversing the path segment
up to its return pairs equal summands. At the first position reverse the entire
path, and at the second position the first two rows coincide. The sum over all
starting vertices vanishes. An odd number of copies gives the original value.

The rational alternation proof at the start of this file is adapted from the
project's PR #114886, commit 5f16778ad4e029c2b42bbe957d9ed26e221e5f28. Earlier
project note #554786 records its integer specialization. The original question
and coefficient computations are due to Fan Ge, with further observations by
Max Alekseyev and Fedor Petrov.

Project reduction: https://github.com/lefttosolve2/open-math-agents/pull/114886
Original question: https://mathoverflow.net/questions/385398
-/
namespace FanGeCertificate

open Finset MvPolynomial
open OMA.S_mo_385398 (D)

private abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℚ

private noncomputable def base (n : ℕ) : Poly n :=
  (Matrix.vandermonde (OMA.S_mo_385398.diffs n 1)).det

private noncomputable def vand (n : ℕ) : Poly n :=
  (Matrix.vandermonde (fun i : Fin n => (X i : Poly n))).det

private noncomputable def alt {n : ℕ} (p : Poly n) : Poly n :=
  ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : Poly n) * rename σ p

private theorem rename_base {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    rename (R := ℚ) σ (base n) = (Matrix.vandermonde (OMA.S_mo_385398.diffs n σ)).det := by
  classical
  unfold base
  change (rename (R := ℚ) σ).toRingHom _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.vandermonde_apply, map_pow]
  congr 1
  simp only [OMA.S_mo_385398.diffs, map_sub, Equiv.Perm.one_apply]
  split <;> simp

private theorem D_eq_alt (n : ℕ) : D n = alt (base n) := by
  unfold D alt
  simp_rw [rename_base]

private theorem base_degree (n : ℕ) :
    (base n).totalDegree ≤ ∑ i : Fin n, (i : ℕ) := by
  classical
  rw [base, Matrix.det_apply']
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [show ((Equiv.Perm.sign σ : ℤ) : Poly n) =
      C (R := ℚ) ((Equiv.Perm.sign σ : ℤ) : ℚ) by simp, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Matrix.vandermonde_apply]
  have hd (j : Fin n) : (OMA.S_mo_385398.diffs n 1 j).totalDegree ≤ 1 := by
    unfold OMA.S_mo_385398.diffs
    refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
    split <;> simp [totalDegree_X]
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (i : ℕ) (hd (σ i)))

private theorem exponents_are_perm {n : ℕ} (s : Fin n → ℕ)
    (hinj : Function.Injective s)
    (hsum : (∑ i : Fin n, s i) ≤ ∑ i : Fin n, (i : ℕ)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, s i = (σ i : ℕ) := by
  classical
  let values : Finset ℕ := Finset.univ.image s
  have hcard : values.card = n := by
    simp [values, Finset.card_image_of_injective _ hinj]
  let sorted := values.orderEmbOfFin hcard
  have lower : ∀ k (hk : k < n), k ≤ sorted ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hkn : k < n := by omega
      have hs : sorted ⟨k, hkn⟩ < sorted ⟨k+1, hk⟩ :=
        sorted.strictMono (by exact Nat.lt_succ_self k)
      have hi := ih hkn
      omega
  have hsorted_sum : (∑ i : Fin n, sorted i) = ∑ i : Fin n, s i := by
    have h₁ : (∑ i : Fin n, sorted i) = ∑ v ∈ values, v := by
      have hi := Finset.sum_image (f := id) (s := (Finset.univ : Finset (Fin n)))
        (g := (sorted : Fin n → ℕ)) sorted.injective.injOn
      rw [Finset.image_orderEmbOfFin_univ] at hi
      exact hi.symm
    exact h₁.trans (Finset.sum_image hinj.injOn)
  have hsorted (i : Fin n) : sorted i = (i : ℕ) := by
    by_contra hne
    have hlt : (∑ j : Fin n, (j : ℕ)) < ∑ j : Fin n, sorted j :=
      Finset.sum_lt_sum (fun j _ => lower j j.isLt)
        ⟨i, Finset.mem_univ _, by
          have hi := lower i i.isLt
          change (i : ℕ) ≤ sorted i at hi
          omega⟩
    rw [hsorted_sum] at hlt
    omega
  have hbound (i : Fin n) : s i < n := by
    have hm : s i ∈ values := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    let j := (values.orderIsoOfFin hcard).symm ⟨s i, hm⟩
    have hj : sorted j = s i := by
      change ((values.orderIsoOfFin hcard) j : ℕ) = s i
      exact congrArg Subtype.val ((values.orderIsoOfFin hcard).apply_symm_apply ⟨s i, hm⟩)
    rw [← hj, hsorted]
    exact j.isLt
  let f : Fin n → Fin n := fun i => ⟨s i, hbound i⟩
  have hf : Function.Injective f := fun i j h => hinj (congrArg Fin.val h)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun _ => rfl⟩

private theorem alt_monomial {n : ℕ} (s : Fin n →₀ ℕ) (a : ℚ) :
    alt (monomial s a : Poly n) =
    C a * (Matrix.of fun (i j : Fin n) => (X i : Poly n) ^ s j).det := by
  classical
  rw [alt, Matrix.det_apply', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [map_mul, rename_C, map_prod, map_pow, rename_X, Matrix.of_apply]
  ring

private theorem alt_monomial_factor {n : ℕ} (s : Fin n →₀ ℕ) (a : ℚ)
    (h : (∑ i : Fin n, s i) ≤ ∑ i : Fin n, (i : ℕ)) :
    ∃ c : ℚ, alt (monomial s a : Poly n) = C c * vand n := by
  classical
  rw [alt_monomial]
  by_cases hs : Function.Injective s
  · obtain ⟨σ, hσ⟩ := exponents_are_perm s hs h
    have hm : (Matrix.of fun (i j : Fin n) => (X i : Poly n) ^ s j) =
        (Matrix.vandermonde (fun i : Fin n => (X i : Poly n))).submatrix id σ := by
      ext i j
      simp [Matrix.vandermonde_apply, hσ]
    refine ⟨a * ((Equiv.Perm.sign σ : ℤ) : ℚ), ?_⟩
    rw [hm, Matrix.det_permute', map_mul, mul_assoc, vand]
    simp
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j : Fin n, s i = s j ∧ i ≠ j := by
      by_contra! h
      exact hs h
    have hz : (Matrix.of fun (k l : Fin n) => (X k : Poly n) ^ s l).det = 0 := by
      apply Matrix.det_zero_of_column_eq hne
      intro k
      simp [hij]
    exact ⟨0, by simp [hz]⟩

private theorem alt_sum {n : ℕ} {ι : Type} (t : Finset ι) (p : ι → Poly n) :
    alt (∑ i ∈ t, p i) = ∑ i ∈ t, alt (p i) := by
  unfold alt
  simp_rw [map_sum, Finset.mul_sum]
  exact Finset.sum_comm

private theorem D_factor (n : ℕ) : ∃ c : ℚ, D n = C c * vand n := by
  classical
  have ha (s : (base n).support) :
      ∃ c : ℚ, alt (monomial s.1 (coeff s.1 (base n))) = C c * vand n := by
    have h := (le_totalDegree s.2).trans (base_degree n)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    exact alt_monomial_factor _ _ h
  choose c hc using ha
  refine ⟨∑ s : (base n).support, c s, ?_⟩
  rw [D_eq_alt, map_sum, Finset.sum_mul]
  have hbase : base n =
      ∑ s : (base n).support, monomial s.1 (coeff s.1 (base n)) := by
    exact (MvPolynomial.as_sum (base n)).trans
      (Finset.sum_coe_sort (base n).support
        (fun s => monomial s (coeff s (base n)))).symm
  conv_lhs => arg 1; rw [hbase]
  rw [alt_sum]
  exact Finset.sum_congr rfl fun s _ => hc s


end FanGeCertificate


open scoped BigOperators

/-- Evaluating the integer binomial basis at arbitrary integer nodes divides the
ordinary Vandermonde determinant by the product of the column factorials. -/
theorem det_choose_mul_factorials_eq_vandermonde {n : ℕ} (x : Fin n → ℤ) :
    (Matrix.of (fun i j : Fin n => Ring.choose (x i) j.val)).det *
        (∏ j : Fin n, (j.val.factorial : ℤ)) =
      (Matrix.vandermonde x).det := by
  rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x
    (fun j => descPochhammer ℤ j.val)
    (fun j => descPochhammer_natDegree ℤ j.val)
    (fun j => monic_descPochhammer ℤ j.val)]
  rw [mul_comm, ← Matrix.det_mul_row]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Polynomial.eval_eq_smeval, Ring.descPochhammer_eq_factorial_smul_choose,
    nsmul_eq_mul]


namespace MO385398

/-- The Vandermonde determinant on the integer points (1,\ldots,n). -/
theorem det_vandermonde_grid (n : ℕ) :
    (Matrix.vandermonde (fun i : Fin n => (i.val : ℤ) + 1)).det =
      ∏ i : Fin n, (i.val.factorial : ℤ) := by
  cases n with
  | zero => simp
  | succ k =>
    rw [Matrix.det_vandermonde_add, Matrix.det_vandermonde_id_eq_superFactorial]
    exact_mod_cast (Fin.prod_univ_eq_prod_range Nat.factorial (k + 1)).trans
      (Nat.prod_range_succ_factorial k) |>.symm

theorem factorial_product_pos (n : ℕ) : 0 < ∏ i : Fin n, (i.val.factorial : ℤ) := by
  exact Finset.prod_pos (fun i _ => by exact_mod_cast Nat.factorial_pos i.val)

theorem factorial_product_ne_zero (n : ℕ) : (∏ i : Fin n, (i.val.factorial : ℤ)) ≠ 0 :=
  (factorial_product_pos n).ne'

theorem det_vandermonde_grid_pos (n : ℕ) :
    0 < (Matrix.vandermonde (fun i : Fin n => (i.val : ℤ) + 1)).det := by
  rw [det_vandermonde_grid]
  exact factorial_product_pos n

theorem det_vandermonde_grid_ne_zero (n : ℕ) :
    (Matrix.vandermonde (fun i : Fin n => (i.val : ℤ) + 1)).det ≠ 0 :=
  (det_vandermonde_grid_pos n).ne'

end MO385398

namespace FanGeCertificate
open Finset MvPolynomial
open OMA.S_mo_385398 (D)

def stepDiff {R : Type*} [Ring R] {n : ℕ} (x : Fin n → R) (σ : Equiv.Perm (Fin n))
    (i : Fin n) : R :=
  x (σ i) - (if h : i.val = 0 then 0 else x (σ ⟨i.val-1,by omega⟩))

def vdet {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) : R :=
  (Matrix.vandermonde x).det

noncomputable def total {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) : R :=
  ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : R) * vdet (stepDiff x σ)

private theorem map_vdet {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    {n : ℕ} (x : Fin n → R) : f (vdet x) = vdet (fun i => f (x i)) := by
  simp [vdet, Matrix.det_vandermonde]

private theorem map_total {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    {n : ℕ} (x : Fin n → R) : f (total x) = total (fun i => f (x i)) := by
  classical
  simp only [total,map_sum,map_mul,map_intCast,map_vdet]
  apply Finset.sum_congr rfl
  intro σ _
  congr 2
  funext i
  unfold stepDiff
  split <;> simp

/-- Factorial-free signed sum at the integer grid 1,...,n. -/
noncomputable def coefficient (n : ℕ) : ℤ :=
  ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) *
    (Matrix.of (fun i j : Fin n => Ring.choose
      (stepDiff (fun u : Fin n => (u.val : ℤ)+1) σ i) j.val)).det

theorem total_grid (n : ℕ) :
    total (fun i : Fin n => (i.val : ℤ)+1) = coefficient n * ∏ i : Fin n, (i.val.factorial : ℤ) := by
  simp only [total,coefficient,Finset.sum_mul,mul_assoc]
  apply Finset.sum_congr rfl
  intro σ _
  rw [det_choose_mul_factorials_eq_vandermonde]
  rfl

theorem polynomial_factor (n : ℕ) :
    D n = C (coefficient n : ℚ) * vand n := by
  obtain ⟨c,hc⟩ := D_factor n
  let x (i : Fin n) : ℤ := (i.val : ℤ)+1
  let e := eval (fun i : Fin n => (x i : ℚ))
  have he := congrArg e hc
  change e (total (fun i : Fin n => (X i : Poly n))) =
    e (C c * vdet (fun i : Fin n => (X i : Poly n))) at he
  simp only [map_total,map_mul,map_vdet,e,eval_X,eval_C] at he
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  have total_cast := map_total f x
  have det_cast := map_vdet f x
  change ((total x : ℤ) : ℚ) = total (fun i => (x i : ℚ)) at total_cast
  change ((vdet x : ℤ) : ℚ) = vdet (fun i => (x i : ℚ)) at det_cast
  rw [← total_cast,← det_cast] at he
  change ((total (fun i : Fin n => (i.val : ℤ)+1) : ℤ) : ℚ) = c * (((Matrix.vandermonde (fun i : Fin n => (i.val : ℤ)+1)).det : ℤ) : ℚ) at he
  rw [total_grid,MO385398.det_vandermonde_grid,Int.cast_mul] at he
  have hz : (((∏ i : Fin n, (i.val.factorial : ℤ)) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast MO385398.factorial_product_ne_zero n
  have eq := mul_right_cancel₀ hz he
  rw [← eq] at hc
  exact hc

theorem total_eq {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) :
    total x = (coefficient n : R) * vdet x := by
  let Z (i : Fin n) : MvPolynomial (Fin n) ℤ := X i
  have integral : total Z = (coefficient n : MvPolynomial (Fin n) ℤ) * vdet Z := by
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) (by exact Int.cast_injective)
    rw [map_total,map_mul,map_intCast,map_vdet]
    have hf := polynomial_factor n
    change total (fun i : Fin n => (X i : Poly n)) = C (coefficient n : ℚ) * vdet (fun i : Fin n => (X i : Poly n)) at hf
    simpa [Z] using hf
  let f := eval₂Hom (Int.castRingHom R) x
  have h := congrArg f integral
  rw [map_total,map_mul,map_intCast,map_vdet] at h
  simpa [f,Z] using h

end FanGeCertificate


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


namespace VdmParity

/-- Right multiplication by a nontrivial involution pairs equal summands. -/
theorem perm_sum_zero {R : Type*} [CommRing R] [CharP R 2] {n : ℕ}
    (τ : Equiv.Perm (Fin n)) (hne : τ ≠ 1) (hinv : τ * τ = 1)
    (f : Equiv.Perm (Fin n) → R) (hf : ∀ σ, f (σ * τ) = f σ) :
    ∑ σ, f σ = 0 := by
  refine Finset.sum_ninvolution (fun σ => σ * τ) ?_ ?_ (fun _ => Finset.mem_univ _) ?_
  · intro σ
    rw [hf σ, CharTwo.add_self_eq_zero]
  · exact fun _ _ heq => hne (mul_left_cancel (heq.trans (mul_one _).symm))
  · intro σ
    rw [mul_assoc, hinv, mul_one]

/-- Reindex the inner sum by each permutation, then return to root-first summation. -/
theorem sum_perm_reindex {R : Type*} [AddCommMonoid R] {n : ℕ}
    (g : Fin n → Equiv.Perm (Fin n) → R) :
    ∑ r : Fin n, ∑ σ : Equiv.Perm (Fin n), g r σ =
      ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n), g (σ j) σ := by
  calc
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ r : Fin n, g r σ := Finset.sum_comm
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n, g (σ j) σ :=
      Finset.sum_congr rfl (fun σ _ => (Equiv.sum_comp σ (fun r => g r σ)).symm)
    _ = _ := Finset.sum_comm

end VdmParity

namespace FanGeCertificate
open VdmParity MvPolynomial

private theorem sign_cast_two {R : Type*} [CommRing R] [CharP R 2] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) : (((Equiv.Perm.sign σ : ℤ)) : R) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h,CharTwo.neg_eq]

theorem translated_path_sum {R : Type*} [CommRing R] [CharP R 2] {n : ℕ} (x : Fin n → R) (r : Fin n) :
    ∑ σ : Equiv.Perm (Fin n), weight (x ∘ σ) (σ.symm r) = (coefficient n : R) * vdet x := by
  let y := fun i => x i-x r
  have hstep (σ : Equiv.Perm (Fin n)) : stepDiff y σ = rootDiff (x ∘ σ) (σ.symm r) := by
    funext i
    dsimp only [stepDiff,rootDiff,Function.comp_apply,y]
    split <;> simp
  have hv : vdet y = vdet x := Matrix.det_vandermonde_sub x (x r)
  have ht := total_eq y
  rw [hv] at ht
  unfold total at ht
  simpa only [hstep,sign_cast_two,one_mul,vdet,weight] using ht

theorem odd_total_zero {R : Type*} [CommRing R] [CharP R 2] {n : ℕ}
    (hn : 2 ≤ n) (ho : Odd n) (x : Fin n → R) : (coefficient n : R) * vdet x = 0 := by
  let g := fun (r : Fin n) (σ : Equiv.Perm (Fin n)) => weight (x ∘ σ) (σ.symm r)
  have vanishes (j : Fin n) : ∑ σ : Equiv.Perm (Fin n), g (σ j) σ = 0 := by
    change (∑ σ : Equiv.Perm (Fin n), weight (x ∘ σ) (σ.symm (σ j))) = 0
    simp only [Equiv.symm_apply_apply]
    rcases weight_symmetry (R := R) hn j with zero | ⟨τ,hne,hinv,hτ⟩
    · simp [zero]
    · apply perm_sum_zero τ hne hinv
      intro σ
      exact hτ (x ∘ σ)
  have hsum := sum_perm_reindex g
  simp only [vanishes,Finset.sum_const_zero] at hsum
  have hroot (r : Fin n) : (∑ σ : Equiv.Perm (Fin n), g r σ) = (coefficient n : R) * vdet x :=
    translated_path_sum x r
  simp only [hroot,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  obtain ⟨k,hk⟩ := ho
  have c : (n : R) = 1 := by rw [hk]; simp [CharTwo.two_eq_zero]
  rwa [c,one_mul] at hsum

/-- The signed Vandermonde coefficient is even in every odd dimension greater than one. -/
theorem two_dvd_coefficient {n : ℕ} (hn : 2 ≤ n) (ho : Odd n) : 2 ∣ coefficient n := by
  let R := MvPolynomial (Fin n) (ZMod 2)
  let x : Fin n → R := fun i => X i
  have h := odd_total_zero hn ho x
  have hv : vdet x ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr MvPolynomial.X_injective
  have hc := (mul_eq_zero.mp h).resolve_right hv
  have hmod := congrArg (eval (fun _ : Fin n => (0 : ZMod 2))) hc
  have hz : (coefficient n : ZMod 2) = 0 := by simpa [R] using hmod
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (coefficient n) 2).mp hz

/-- Integral factorization of the project's polynomial with an even coefficient in odd dimensions. -/
theorem odd_factorization {n : ℕ} (hn : 2 ≤ n) (ho : Odd n) :
    ∃ b : ℤ, OMA.S_mo_385398.D n =
      MvPolynomial.C ((2*b : ℤ) : ℚ) *
      (Matrix.vandermonde (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℚ))).det := by
  obtain ⟨b,hb⟩ := two_dvd_coefficient hn ho
  refine ⟨b, ?_⟩
  simpa only [hb,vand] using polynomial_factor n

end FanGeCertificate
#print axioms FanGeCertificate.odd_factorization
#print axioms FanGeCertificate.two_dvd_coefficient
#print axioms FanGeCertificate.polynomial_factor


namespace FanGeCertificate.GridCheck
open Finset FanGeCertificate

private noncomputable def integerSum (n : ℕ) : ℤ :=
  total (fun i : Fin n => (i.val : ℤ) + 1)

/-- Evaluate a signed permutation sum by fixing the first entry, then swapping it
with zero to identify the remaining indices with a smaller `Fin`. -/
private def byFirst : (n : ℕ) → (Fin n → ℤ) → ((Fin n → ℤ) → ℤ) → ℤ
  | 0, x, f => f x
  | n+1, x, f => ∑ p : Fin (n+1), (if p = 0 then 1 else -1) *
      byFirst n (fun j => x (Equiv.swap 0 p j.succ)) (fun y => f (Fin.cons (x p) y))

private theorem byFirst_eq (n : ℕ) (x : Fin n → ℤ) (f : (Fin n → ℤ) → ℤ) :
    byFirst n x f = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) * f (x ∘ σ) := by
  induction n with
  | zero => simp [byFirst]
  | succ n ih =>
    rw [byFirst, ← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro p _
    rw [ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Equiv.Perm.decomposeFin.symm_sign, Units.val_mul]
    have he : Fin.cons (x p) ((fun j : Fin n => x (Equiv.swap 0 p j.succ)) ∘ σ) =
        x ∘ Equiv.Perm.decomposeFin.symm (p, σ) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [he, mul_assoc]
    split <;> simp

private def weight {n : ℕ} (x : Fin n → ℤ) : ℤ :=
  let d := fun k : Fin n => x k - if h : k.val = 0 then 0 else x ⟨k.val - 1, by omega⟩
  ∏ i : Fin n, ∏ j ∈ Ioi i, (d j - d i)

private theorem integerSum_eq_fold (n : ℕ) : integerSum n =
    byFirst n (fun i => ((i : ℕ) : ℤ) + 1) weight := by
  rw [byFirst_eq]
  simp only [integerSum, total, vdet, Matrix.det_vandermonde, Int.cast_id]
  rfl

private def weight7 (x : Fin 7 → ℤ) : ℤ :=
  let d0 := x 0
  let d1 := (x 1 - x 0)
  let d2 := (x 2 - x 1)
  let d3 := (x 3 - x 2)
  let d4 := (x 4 - x 3)
  let d5 := (x 5 - x 4)
  let d6 := (x 6 - x 5)
  ((d1 - d0) * (d2 - d0) * (d3 - d0) * (d4 - d0) * (d5 - d0) * (d6 - d0)) *
  ((d2 - d1) * (d3 - d1) * (d4 - d1) * (d5 - d1) * (d6 - d1)) *
  ((d3 - d2) * (d4 - d2) * (d5 - d2) * (d6 - d2)) *
  ((d4 - d3) * (d5 - d3) * (d6 - d3)) *
  ((d5 - d4) * (d6 - d4)) *
  ((d6 - d5))

private theorem weight7_eq (x : Fin 7 → ℤ) : weight x = weight7 x := by
  simp [weight, weight7, Fin.prod_univ_succ, Fin.prod_Ioi_succ,
    Fin.val_succ, Fin.reduceFinMk, mul_assoc]

private def group7 (p : Fin 7) : ℤ :=
  (if p = 0 then 1 else -1) * byFirst 6
    (fun j => ((Equiv.swap 0 p j.succ).val : ℤ) + 1)
    (fun y => weight7 (Fin.cons ((p.val : ℤ) + 1) y))

private theorem sum_group7 : integerSum 7 = ∑ p, group7 p := by
  rw [integerSum_eq_fold, show (@weight 7) = weight7 from funext weight7_eq, byFirst]
  all_goals rfl

set_option maxRecDepth 24000 in
set_option maxHeartbeats 900000 in
private theorem group7_0 : group7 0 = -558428774400 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 900000 in
private theorem group7_1 : group7 1 = 2126418739200 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 900000 in
private theorem group7_2 : group7 2 = -11395360972800 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 900000 in
private theorem group7_3 : group7 3 = 18035542425600 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 900000 in
private theorem group7_4 : group7 4 = -12195206553600 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 900000 in
private theorem group7_5 : group7 5 = 81740316672000 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 900000 in
private theorem group7_6 : group7 6 = -86532074496000 := by decide +kernel

theorem sum_dim_7 : integerSum 7 = -8778792960000 := by
  rw [sum_group7]
  norm_num [Fin.sum_univ_seven, group7_0, group7_1, group7_2, group7_3, group7_4, group7_5, group7_6]


/-- At seven variables the signed Vandermonde polynomial has scalar coefficient −352800. -/
theorem coefficient_seven : coefficient 7 = -352800 := by
  have h := total_grid 7
  change integerSum 7 = _ at h
  rw [sum_dim_7, show (∏ i : Fin 7, (i.val.factorial : ℤ)) = 24883200 by decide] at h
  omega

theorem dim_seven_nonzero : OMA.S_mo_385398.D 7 ≠ 0 := by
  rw [polynomial_factor, coefficient_seven]
  apply mul_ne_zero
  · norm_num
  · exact Matrix.det_vandermonde_ne_zero_iff.mpr MvPolynomial.X_injective

end FanGeCertificate.GridCheck

#print axioms FanGeCertificate.GridCheck.coefficient_seven
#print axioms FanGeCertificate.GridCheck.dim_seven_nonzero
