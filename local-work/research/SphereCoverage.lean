import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1

/-! Finite coverage of the smooth Poincaré target by three literature statements. -/
namespace SphereCoverage
open PoincareConjecture

def bmq : List ℕ := [2, 6, 8, 10, 14, 18, 20, 22, 26, 28, 32, 34, 40, 42, 46, 50, 52,
  54, 58, 60, 66, 68, 70, 74, 80, 82, 90, 98, 100, 102, 104, 106, 110, 114, 116,
  118, 122, 124, 128, 130, 136, 138, 142, 146, 148, 150, 154, 156, 162, 164, 170, 178, 186]

def cdResidues : List ℕ := [72, 144, 168]

def remaining : List ℕ := [140, 152, 158, 160, 166, 172, 174, 180, 182, 184, 188, 190, 192, 196]

def targets : List ℕ := (List.range 201).filter fun n =>
  decide (4 < n ∧ n % 2 = 0 ∧ n ≠ 6 ∧ n ≠ 12 ∧ n ≠ 56 ∧ n ≠ 176)

theorem target_count : targets.length = 94 := by decide +kernel

theorem exact_residual : targets.filter (fun n =>
    decide (140 ≤ n ∧ n % 192 ∉ bmq ∧ n % 192 ∉ cdResidues)) = remaining := by decide +kernel

theorem target_membership (n : ℕ) : n ∈ targets ↔
    4 < n ∧ n ∉ SmoothTrueValues ∧ n % 2 = 0 ∧ n ≤ 200 ∧ n ≠ 176 := by
  simp [targets, SmoothTrueValues]
  omega

theorem assemble {P : ℕ → Prop}
    (hlow : ∀ n ∈ targets, n < 140 → P n)
    (hbmq : ∀ n ∈ targets, n % 192 ∈ bmq → P n)
    (hcd : ∀ n ∈ targets, n % 192 ∈ cdResidues → P n)
    (hrest : ∀ n ∈ remaining, P n) {n : ℕ} (hn : n ∈ targets) : P n := by
  by_cases h : n < 140
  · exact hlow n hn h
  by_cases hb : n % 192 ∈ bmq
  · exact hbmq n hn hb
  by_cases hc : n % 192 ∈ cdResidues
  · exact hcd n hn hc
  apply hrest
  rw [← exact_residual, List.mem_filter]
  exact ⟨hn, by simp [Nat.le_of_not_gt h, hb, hc]⟩

#print axioms exact_residual
#print axioms target_membership
#print axioms assemble
end SphereCoverage
