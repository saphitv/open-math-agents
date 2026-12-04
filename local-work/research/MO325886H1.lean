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

private theorem half_gamma (n : ℕ) :
    Real.Gamma ((n : ℝ)+1/2) = Real.sqrt Real.pi * (w n : ℝ) * Real.Gamma ((n : ℝ)+1) := by
  induction n with
  | zero => simpa [w] using Real.Gamma_one_half_eq
  | succ n ih =>
    push_cast
    rw [show (n : ℝ)+1+1/2 = (n+1/2)+1 by ring,
      Real.Gamma_add_one (s := (n : ℝ)+1/2) (by positivity), ih,
      Real.Gamma_add_one (s := (n : ℝ)+1) (by positivity), w]
    push_cast
    field_simp

theorem normalized : H1 := by
  intro M q
  ext i j
  change _ * q^(i.val+j.val+1) = _ * q^(i.val+j.val+1)
  congr 1
  dsimp [X, rationalMatrix, kernel, rowWeight, colWeight, u, v]
  rw [show (i.val : ℝ)+1-1/2 = i.val+1/2 by ring,
      show (j.val : ℝ)+1+1/2 = (j.val+1/2)+1 by ring,
      Real.Gamma_add_one (s := (j.val : ℝ)+1/2) (by positivity), half_gamma, half_gamma]
  push_cast
  have hi := (Real.Gamma_pos_of_pos (by positivity : 0 < (i.val : ℝ)+1)).ne'
  have hj := (Real.Gamma_pos_of_pos (by positivity : 0 < (j.val : ℝ)+1)).ne'
  have hpi := Real.pi_ne_zero
  have hsq := Real.sq_sqrt Real.pi_pos.le
  rw [show (i.val : ℝ)+1-3/4 = i.val+1/4 by ring,
    show (j.val : ℝ)+1-1/4 = j.val+3/4 by ring]
  generalize ((i.val : ℝ)+1/4)^2 - ((j.val : ℝ)+3/4)^2 = d
  by_cases hd : d = 0
  · simp [hd]
  · field_simp
    ring_nf
    rw [hsq]

end OMA.R_mo_325886_R1
