import OMAReductions.R_Kurepa_kurepa_conjecture_variants_gcd_R3

namespace OMA.KurepaBellMod

open Finset Kurepa

/-- Modular product and sum of prefix products for an interval of length (2^d).
Reducing at every node keeps all stored residues bounded by the modulus. -/
def residueBlock (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, a => ((a + 1) % p, 1 % p)
  | d + 1, a =>
    let x := residueBlock p d a
    let y := residueBlock p d (a + 2 ^ d)
    (x.1 * y.1 % p, (x.2 + x.1 * y.2) % p)

/-- The two outputs compute the full product and the sum of all proper prefix
products. Keeping this statement in `ZMod` avoids huge Nat factorials. -/
theorem residueBlock_spec (p d a : ℕ) :
    ((residueBlock p d a).1 : ZMod p) =
        ∏ i ∈ range (2 ^ d), (↑(a + i + 1) : ZMod p) ∧
    ((residueBlock p d a).2 : ZMod p) =
        ∑ j ∈ range (2 ^ d), ∏ i ∈ range j, (↑(a + i + 1) : ZMod p) := by
  induction d generalizing a with
  | zero => simp [residueBlock, ZMod.natCast_mod]
  | succ d ih =>
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    obtain ⟨hx₁, hx₂⟩ := ih a
    obtain ⟨hy₁, hy₂⟩ := ih (a + 2 ^ d)
    rw [residueBlock, hpow]
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, hx₁, hx₂, hy₁, hy₂]
    constructor
    · rw [prod_range_add]
      simp only [Nat.cast_add, add_assoc]
    · rw [sum_range_add, mul_sum]
      simp only [prod_range_add, Nat.cast_add, add_assoc]

/-- A block starting at zero computes the usual factorial and left factorial. -/
theorem residueBlock_zero (p d : ℕ) :
    ((residueBlock p d 0).1 : ZMod p) = (2 ^ d).factorial ∧
    ((residueBlock p d 0).2 : ZMod p) = left_factorial (2 ^ d) := by
  have hfac (n : ℕ) :
      (∏ i ∈ range n, (↑(0 + i + 1) : ZMod p)) = n.factorial := by
    rw [← Nat.cast_prod]
    simp only [Nat.zero_add, prod_range_add_one_eq_factorial]
  obtain ⟨h₁, h₂⟩ := residueBlock_spec p d 0
  refine ⟨h₁.trans (hfac _), h₂.trans ?_⟩
  simp only [hfac, left_factorial, Nat.cast_sum]

private theorem residue_sum_65537 :
    (1 : ZMod 65537) + (16921 + 65536) = 16921 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
/-- A kernel-checkable residue certificate for the Bell value at a Fermat
prime past the previously formalized bounded check. -/
theorem bell_65536_mod_65537 :
    ((65536 : ℕ).bell : ZMod 65537) = 16921 := by
  have h : residueBlock 65537 16 0 = (65536, 16921) := by decide +kernel
  have hs := residueBlock_zero 65537 16
  change ((residueBlock 65537 16 0).1 : ZMod 65537) = (65536 : ℕ).factorial ∧
    ((residueBlock 65537 16 0).2 : ZMod 65537) = left_factorial 65536 at hs
  rw [h] at hs
  letI : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  have hbell := OMA.R_Kurepa_kurepa_conjecture_variants_gcd_R3.bell_eq (p := 65537)
  change ((65536 : ℕ).bell : ZMod 65537) = 1 + left_factorial 65537 at hbell
  have hsucc : left_factorial 65537 = left_factorial 65536 + (65536 : ℕ).factorial := by
    unfold left_factorial
    exact sum_range_succ Nat.factorial 65536
  rw [hbell, hsucc, Nat.cast_add, ← hs.1, ← hs.2]
  exact residue_sum_65537

end OMA.KurepaBellMod
#print axioms OMA.KurepaBellMod.residueBlock_spec
#print axioms OMA.KurepaBellMod.residueBlock_zero
#print axioms OMA.KurepaBellMod.bell_65536_mod_65537
