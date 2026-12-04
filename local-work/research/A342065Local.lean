import Mathlib

theorem four_admissible : ∀ p : ℕ, p.Prime → ∃ q : ℕ,
    let y := 2*q+1
    ¬ p ∣ q*y*(y^2+y+1)*(y^6+y^3+1) := by
  intro p hp
  by_cases h : p ∣ 29523
  · refine ⟨2, ?_⟩
    change ¬ p ∣ 4882810
    intro h₂
    have hg : p ∣ Nat.gcd 29523 4882810 := Nat.dvd_gcd h h₂
    have hone : Nat.gcd 29523 4882810 = 1 := by decide
    exact hp.not_dvd_one (hone ▸ hg)
  · exact ⟨1, h⟩
