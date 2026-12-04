import OMAStatements.S_mo_325886

/-!
# An explicit sum for Hucht's Gram determinant

The half-integer gamma factors give rational row and column weights. Expanding
the finite Gram determinant by Cauchy–Binet and applying the Cauchy double
alternant to each minor gives the finite identity H2. Squaring removes the
choice of sign in the two Vandermonde products. H3 is a scalar series over
pairs of finite index sets. The proof of the reduction exhausts these pairs
by the two leading index ranges.
-/

namespace OMA.R_mo_325886_R1

open Filter Matrix OMA.S_mo_325886

/-- Successive central binomial coefficients divided by powers of four. -/
def w : ℕ → ℚ
  | 0 => 1
  | n+1 => w n * (2*(n : ℚ)+1) / (2*(n+1))

def u (i : ℕ) : ℚ := i + 1/4
def v (j : ℕ) : ℚ := j + 3/4
def rowWeight (i : ℕ) : ℚ := w i * u i
def colWeight (j : ℕ) : ℚ := (2*j+1 : ℚ) * w j

def kernel (i j : ℕ) : ℚ :=
  rowWeight i * colWeight j / (u i ^ 2 - v j ^ 2)

def rationalMatrix (M : ℕ) (q : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  fun i j => (kernel i.val j.val : ℝ) * q^(i.val+j.val+1)

def vandermondeProduct (f : ℕ → ℚ) (s : Finset ℕ) : ℚ :=
  ∏ i ∈ s, ∏ j ∈ s.filter (i < ·), (f j - f i)

/-- The squared minor weight, independent of the nome. -/
def weight (r c : Finset ℕ) : ℚ :=
  if r.card = c.card then
    ((∏ i ∈ r, rowWeight i) * (∏ j ∈ c, colWeight j) *
      vandermondeProduct (fun i => u i ^ 2) r * vandermondeProduct (fun j => v j ^ 2) c /
      (∏ i ∈ r, ∏ j ∈ c, (u i ^ 2 - v j ^ 2))) ^ 2
  else 0

def term (q : ℝ) (s : Finset ℕ × Finset ℕ) : ℝ :=
  (weight s.1 s.2 : ℝ) * q^(2*(s.1.card + s.1.sum id + s.2.sum id))

def box (M : ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  (Finset.range M).powerset ×ˢ (Finset.range M).powerset

/-- Half-integer gamma normalization of the original matrix. -/
def H1 : Prop := ∀ M q, X M q = rationalMatrix M q

/-- The finite Gram expansion including every squared Cauchy minor. -/
def H2 : Prop := ∀ (M : ℕ) (q : ℝ),
  (1 + (rationalMatrix M q)ᵀ * rationalMatrix M q).det = ∑ s ∈ box M, term q s

/-- The scalar Euler product evaluation. The summands involve only rational
numbers and nonnegative integer powers of the nome. -/
def H3 : Prop := ∀ q : ℝ, 0 < q → q < 1 →
  HasSum (term q) ((∏' k : ℕ, (1 - q^(2*(k+1)))) ^ (-(1/4 : ℝ)))

private theorem box_exhausts : Tendsto box atTop atTop := by
  apply tendsto_atTop.2
  intro U
  let I := U.biUnion fun s => s.1 ∪ s.2
  filter_upwards [eventually_ge_atTop (I.sup id + 1)] with M hM
  intro p hp
  have bound (x : ℕ) (hx : x ∈ p.1 ∪ p.2) : x < M := by
    have hi : x ∈ I := Finset.mem_biUnion.mpr ⟨p, hp, hx⟩
    have hl : x ≤ I.sup id := Finset.le_sup (f := id) hi
    omega
  exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (fun x hx =>
    Finset.mem_range.mpr (bound x (Finset.mem_union_left _ hx))),
    Finset.mem_powerset.mpr (fun x hx =>
    Finset.mem_range.mpr (bound x (Finset.mem_union_right _ hx)))⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_325886.main := by
  intro h1 h2 h3 q hq hq1
  unfold H1 at h1
  unfold H2 at h2
  simp_rw [h1, h2]
  exact (h3 q hq hq1).comp box_exhausts

end OMA.R_mo_325886_R1
