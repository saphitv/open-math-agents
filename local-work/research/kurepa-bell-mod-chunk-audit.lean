import OMAReductions.R_Kurepa_kurepa_conjecture_variants_gcd_R3

namespace OMA.KurepaBellMod

open Finset Kurepa

private def joinBlocks (p : ℕ) (x y : ℕ × ℕ) : ℕ × ℕ :=
  (x.1 * y.1 % p, (x.2 + x.1 * y.2) % p)

/-- Modular product and sum of prefix products for an interval of length (2^d).
Reducing at every node keeps all stored residues bounded by the modulus. -/
def residueBlock (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, a => ((a + 1) % p, 1 % p)
  | d + 1, a =>
    joinBlocks p (residueBlock p d a) (residueBlock p d (a + 2 ^ d))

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
    simp only [joinBlocks, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, hx₁, hx₂, hy₁, hy₂]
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

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem block_0 : residueBlock 65537 13 0 = (128, 34664) := by
  decide +kernel

private theorem block_1 : residueBlock 65537 13 8192 = (257, 14805) := by
  decide +kernel

private theorem block_2 : residueBlock 65537 13 16384 = (256, 21775) := by
  decide +kernel

private theorem block_3 : residueBlock 65537 13 24576 = (257, 58898) := by
  decide +kernel

private theorem block_4 : residueBlock 65537 13 32768 = (257, 9907) := by
  decide +kernel

private theorem block_5 : residueBlock 65537 13 40960 = (256, 32142) := by
  decide +kernel

private theorem block_6 : residueBlock 65537 13 49152 = (257, 38751) := by
  decide +kernel

private theorem block_7 : residueBlock 65537 13 57344 = (128, 61855) := by
  decide +kernel

private theorem block_65537 : residueBlock 65537 16 0 = (65536, 16921) := by
  change joinBlocks 65537 (joinBlocks 65537 (joinBlocks 65537 (residueBlock 65537 13 0)
      (residueBlock 65537 13 8192))
      (joinBlocks 65537 (residueBlock 65537 13 16384)
      (residueBlock 65537 13 24576)))
      (joinBlocks 65537 (joinBlocks 65537 (residueBlock 65537 13 32768)
      (residueBlock 65537 13 40960))
      (joinBlocks 65537 (residueBlock 65537 13 49152)
      (residueBlock 65537 13 57344))) = _
  rw [block_0, block_1, block_2, block_3, block_4, block_5, block_6, block_7] <;> decide

private theorem residue_sum_65537 :
    (1 : ZMod 65537) + (16921 + 65536) = 16921 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
/-- A kernel-checkable residue certificate for the Bell value at a Fermat
prime past the previously formalized bounded check. -/
theorem bell_65536_mod_65537 :
    ((65536 : ℕ).bell : ZMod 65537) = 16921 := by
  have h := block_65537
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
