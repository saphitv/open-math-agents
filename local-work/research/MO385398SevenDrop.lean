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
