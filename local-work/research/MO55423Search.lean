import Mathlib

/-!
An exhaustive arithmetic search for a rational point of infinite order.
The only external input for soundness is the rational torsion bound (Mazur,
Modular curves and the Eisenstein ideal, Theorem 7′, https://doi.org/10.1007/BF02684339).
This does not assert that such a point is a trace from a modular parametrization.
-/

namespace RationalPointSearch

abbrev Curve := WeierstrassCurve.Affine ℚ

/-- Fractions of numerator bounded in absolute value by B and positive denominator at most B. -/
def grid (B : ℕ) : Finset ℚ :=
  ((Finset.range (2*B+1)) ×ˢ (Finset.range B)).image
    (fun q : ℕ × ℕ => (((q.1 : ℤ) - B : ℤ) : ℚ) / ((q.2+1 : ℕ) : ℚ))

def height (q : ℚ) : ℕ := max q.num.natAbs q.den

theorem mem_grid_of_height_le {q : ℚ} {B : ℕ} (h : height q ≤ B) : q ∈ grid B := by
  obtain ⟨hn,hd⟩ := max_le_iff.mp h
  have h' : |q.num| ≤ (B : ℤ) := Int.natCast_natAbs q.num ▸ (Int.ofNat_le.mpr hn)
  obtain ⟨lo,hi⟩ := abs_le.mp h'
  have denpos := q.den_pos
  have en : (((q.num+B).toNat : ℤ) - B) = q.num := by omega
  have ed : q.den-1+1 = q.den := by omega
  apply Finset.mem_image.mpr
  refine ⟨((q.num+B).toNat,q.den-1),Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by dsimp;omega), Finset.mem_range.mpr (by dsimp;omega)⟩,?_⟩
  change ((((q.num + B).toNat : ℤ) - B : ℤ) : ℚ) / ((q.den-1+1 : ℕ) : ℚ) = q
  rw [en,ed,q.num_div_den]

/-- A direct coordinate check avoids evaluating a bivariate polynomial data structure. -/
private def Regular (E : Curve) (x y : ℚ) : Prop :=
  y^2 + E.a₁*x*y + E.a₃*y = x^3 + E.a₂*x^2 + E.a₄*x + E.a₆ ∧
  (E.a₁*y - (3*x^2 + 2*E.a₂*x + E.a₄) ≠ 0 ∨ 2*y + E.a₁*x + E.a₃ ≠ 0)

private instance (E : Curve) (x y : ℚ) : Decidable (Regular E x y) := by
  unfold Regular
  infer_instance

private theorem regular_iff (E : Curve) (x y : ℚ) : Regular E x y ↔ E.Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
  rfl

private def affine {E : Curve} : E.Point → Bool
  | .zero => false
  | .some .. => true

private theorem affine_iff {E : Curve} (P : E.Point) : affine P = true ↔ P ≠ 0 := by
  cases P with
  | zero => simp [affine, WeierstrassCurve.Affine.Point.zero_def]
  | some _ _ h => simp [affine, WeierstrassCurve.Affine.Point.some_ne_zero h]

/-- Test twelve small multiples instead of computing a single very large multiple. -/
def passes {E : Curve} (P : E.Point) : Bool :=
  (List.range 12).all (fun i => affine ((i+1) • P))

theorem passes_iff {E : Curve} (P : E.Point) :
    passes P = true ↔ ∀ n : ℕ, 0 < n → n ≤ 12 → n • P ≠ 0 := by
  simp only [passes, List.all_eq_true, List.mem_range, affine_iff]
  constructor
  · intro h n hn hb
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact h i (by omega)
  · intro h i hi
    exact h _ (by omega) (by omega)

def accepts (E : Curve) (x y : ℚ) : Bool :=
  if h : Regular E x y then passes (.some x y ((regular_iff E x y).mp h) : E.Point) else false

/-- The executable search returns coordinates together as a finite set. -/
def search (E : Curve) (B : ℕ) : Finset (ℚ × ℚ) :=
  ((grid B) ×ˢ (grid B)).filter (fun xy => accepts E xy.1 xy.2)

theorem search_sound (E : Curve)
    (bound : ∀ P : E.Point, IsOfFinAddOrder P → addOrderOf P ≤ 12)
    {B : ℕ} {x y : ℚ} (found : (x,y) ∈ search E B) :
    ∃ h : E.Nonsingular x y, ¬ IsOfFinAddOrder (.some x y h : E.Point) := by
  have ha : accepts E x y = true := (Finset.mem_filter.mp found).2
  unfold accepts at ha
  split at ha
  next h =>
    let P : E.Point := .some x y ((regular_iff E x y).mp h)
    refine ⟨(regular_iff E x y).mp h,fun ht => ?_⟩
    exact (passes_iff P).mp ha _ ht.addOrderOf_pos (bound P ht) (addOrderOf_nsmul_eq_zero P)
  next => contradiction

/-- The rank assumption proves success at a finite height without any torsion bound. -/
theorem search_eventually_nonempty (E : Curve) (rank : 1 ≤ Module.finrank ℤ E.Point) :
    ∃ B₀ : ℕ, ∀ B ≥ B₀, (search E B).Nonempty := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank rank
  have inf : ¬ IsOfFinAddOrder (v 0) := by
    intro ht
    obtain ⟨n,hn,he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
    have hz : (n : ℤ) = 0 := hv.eq_zero_of_smul_mem_span 0 n (by
      rw [Nat.cast_smul_eq_nsmul, he]
      exact Submodule.zero_mem _)
    omega
  generalize hP : v 0 = P at inf
  cases P with
  | zero => exact False.elim (inf IsOfFinAddOrder.zero)
  | some x y hg =>
    refine ⟨max (height x) (height y), fun B hB => ⟨(x,y),?_⟩⟩
    obtain ⟨hx,hy⟩ := max_le_iff.mp hB
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨mem_grid_of_height_le hx,mem_grid_of_height_le hy⟩,?_⟩
    change accepts E x y = true
    rw [accepts,dif_pos ((regular_iff E x y).mpr hg),passes_iff]
    exact fun n hn _ he => inf (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hn,he⟩)

private theorem exists_height (E : Curve) (rank : 1 ≤ Module.finrank ℤ E.Point) :
    ∃ B, (search E B).Nonempty := by
  obtain ⟨B,hB⟩ := search_eventually_nonempty E rank
  exact ⟨B,hB B le_rfl⟩

/-- Searches successive boxes and returns all certificates in the first nonempty box. -/
def firstHits (E : Curve) (rank : 1 ≤ Module.finrank ℤ E.Point) :
    {s : Finset (ℚ × ℚ) // s.Nonempty} :=
  ⟨search E (Nat.find (exists_height E rank)),Nat.find_spec (exists_height E rank)⟩

theorem firstHits_sound (E : Curve) (rank : 1 ≤ Module.finrank ℤ E.Point)
    (bound : ∀ P : E.Point, IsOfFinAddOrder P → addOrderOf P ≤ 12)
    {x y : ℚ} (h : (x,y) ∈ (firstHits E rank).val) :
    ∃ hg : E.Nonsingular x y, ¬ IsOfFinAddOrder (.some x y hg : E.Point) :=
  search_sound E bound h

/-- Take a deterministic pair in the first successful box. -/
def selectPair (s : Finset (ℚ × ℚ)) (hs : s.Nonempty) : {p // p ∈ s} := by
  let ordered := s.image (toLex : ℚ × ℚ → ℚ ×ₗ ℚ)
  have hn : ordered.Nonempty := hs.image _
  let m := ordered.min' hn
  refine ⟨ofLex m,?_⟩
  obtain ⟨p,hp,hm⟩ := Finset.mem_image.mp (ordered.min'_mem hn)
  change toLex p = m at hm
  simpa only [← hm,ofLex_toLex] using hp

/-- Under the rational torsion bound, return one point with its infinite-order proof. -/
def construct (E : Curve) (rank : 1 ≤ Module.finrank ℤ E.Point)
    (bound : ∀ P : E.Point, IsOfFinAddOrder P → addOrderOf P ≤ 12) :
    {P : E.Point // ¬ IsOfFinAddOrder P} := by
  let hits := firstHits E rank
  let point := selectPair hits.val hits.property
  have cert := firstHits_sound E rank bound point.property
  have hg : E.Nonsingular point.val.1 point.val.2 := cert.choose
  exact ⟨.some _ _ hg,cert.choose_spec⟩

/-- The rational Weierstrass model y²+y=x³+x²−2x. -/
def sample : Curve := ⟨0,1,1,-2,0⟩

theorem sample_discriminant : sample.Δ = 389 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
theorem sample_accepts : accepts sample 0 0 = true := by decide +kernel

end RationalPointSearch
#print axioms RationalPointSearch.construct
#print axioms RationalPointSearch.search_sound
#print axioms RationalPointSearch.search_eventually_nonempty
#print axioms RationalPointSearch.sample_accepts
#eval (RationalPointSearch.search RationalPointSearch.sample 1).card
#eval (RationalPointSearch.selectPair (RationalPointSearch.search RationalPointSearch.sample 1)
  (by decide +kernel)).val
