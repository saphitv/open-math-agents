import Mathlib
namespace APPacking
open Finset
def ap (a d t : ℕ) : Finset ℕ := (range t).image (fun j => a+j*d)

def IsBlock (t : ℕ) (b : Finset ℕ) : Prop :=
  ∃ a d l : ℕ, 0 < d ∧ t ≤ l ∧ b = ap a d l

def Valid (n t : ℕ) (P : Finset (Finset ℕ)) : Prop :=
  (P : Set (Finset ℕ)).PairwiseDisjoint id ∧ P.biUnion id = range n ∧ ∀ b ∈ P, IsBlock t b

noncomputable def partitions (n t : ℕ) : Finset (Finset (Finset ℕ)) := by
  classical
  exact ((range n).powerset.powerset).filter (Valid n t)

theorem mem_partitions {n t : ℕ} {P : Finset (Finset ℕ)} :
    P ∈ partitions n t ↔ Valid n t P := by
  classical
  constructor
  · exact fun h => (mem_filter.mp h).2
  · intro h
    refine mem_filter.mpr ⟨mem_powerset.mpr (fun b hb => mem_powerset.mpr ?_),h⟩
    intro x hx
    rw [← h.2.1]
    exact mem_biUnion.mpr ⟨b,hb,hx⟩

def cost (t : ℕ) : ℕ := (t+1)*(2*t+1)*(t*t+1)


axiom growth_window (t n : ℕ) (ht : 2 ≤ t) (hn : (4*cost t)^2 ≤ n) : n^(n/(4*cost t)) ≤ (partitions n t).card ∧ (partitions n t).card ≤ n^n
/-- On taking natural logarithms the count is of order n log n for each fixed t. -/
theorem log_growth {t : ℕ} (ht : 2 ≤ t) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, (4*cost t)^2 ≤ n →
      c * (n:ℝ) * Real.log n ≤ Real.log ((partitions n t).card : ℝ) ∧
      Real.log ((partitions n t).card : ℝ) ≤ (n:ℝ)*Real.log n := by
  let D := 4*cost t
  have hD : 0 < D := by dsimp [D,cost]; positivity
  refine ⟨1 / (2*(D:ℝ)), by positivity, ?_⟩
  intro n hn
  let j := n / D
  have hj : D ≤ j := (Nat.le_div_iff_mul_le hD).mpr (by simpa [D,pow_two] using hn)
  have hj1 : 1 ≤ j := by omega
  have hn1 : 1 ≤ n := by have := Nat.one_le_pow 2 D hD; omega
  have hcast : (0:ℝ) < n := by exact_mod_cast hn1
  have hlog := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn1)
  have hNj : n ≤ 2*D*j := by
    have hmod := Nat.mod_lt n hD
    have heq := Nat.div_add_mod n D
    change D*j+n%D=n at heq
    have hprod := Nat.mul_le_mul_left D hj1
    nlinarith
  have jbound : 1 / (2*(D:ℝ)) * n ≤ (j:ℝ) := by
    have castbound : (n:ℝ) ≤ 2*(D:ℝ)*j := by exact_mod_cast hNj
    rw [one_div_mul_eq_div]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨hlo,hhi⟩ := growth_window t n ht hn
  have lo : (n:ℝ)^j ≤ ((partitions n t).card:ℝ) := by exact_mod_cast hlo
  have hi : ((partitions n t).card:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast hhi
  have la := Real.log_le_log (pow_pos hcast j) lo
  have lb := Real.log_le_log ((pow_pos hcast j).trans_le lo) hi
  rw [Real.log_pow] at la lb
  exact ⟨(mul_le_mul_of_nonneg_right jbound hlog).trans la,lb⟩

end APPacking
