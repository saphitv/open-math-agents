import OMAStatements.S_mo_158476

namespace SylowIsolation
open Subgroup
/-- No smaller power of r has the same residue modulo q as an r-power dividing n. -/
def Avoid (n q r : ℕ) : Prop :=
  ∀ a b : ℕ, r ^ a ∣ n → b < a → r ^ b % q ≠ r ^ a % q

theorem centralizes_of_avoid {G : Type*} [Group G] [Finite G] {n q r : ℕ}
    [Fact q.Prime] [Fact r.Prime] (H K : Subgroup G) (hH : IsPGroup q H)
    (hK : IsPGroup r K) (hn : Nat.card K ∣ n) (hab : Avoid n q r)
    (hHK : H ≤ normalizer (K : Set G)) : H ≤ centralizer (K : Set G) := by
  let _ := MulDistribMulAction.compHom K (K.normalizerMonoidHom.comp (Subgroup.inclusion hHK))
  let F : Subgroup K :=
    { carrier := MulAction.fixedPoints H K
      one_mem' := fun h => smul_one h
      mul_mem' := fun {x y} hx hy h => by rw [smul_mul', hx h, hy h]
      inv_mem' := fun {x} hx h => by rw [smul_inv', hx h] }
  obtain ⟨a, ha⟩ := hK.exists_card_eq
  obtain ⟨b, hb⟩ := (hK.to_subgroup F).exists_card_eq
  have hres : Nat.card F % q = Nat.card K % q := (hH.card_modEq_card_fixedPoints K).symm
  rw [ha, hb] at hres
  have hab' : a ≤ b := by
    by_contra! hlt
    exact hab a b (ha ▸ hn) hlt hres
  have htop : F = ⊤ := F.eq_top_of_le_card (by
    rw [ha, hb]
    exact pow_le_pow_right₀ (Fact.out : r.Prime).one_lt.le hab')
  intro h hh
  apply mem_centralizer_iff.mpr
  intro k hk
  have hfixed : (⟨k, hk⟩ : K) ∈ F := htop ▸ Subgroup.mem_top _
  have hconj := congrArg Subtype.val (hfixed (⟨h, hh⟩ : H))
  change h * k * h⁻¹ = k at hconj
  exact (mul_inv_eq_iff_eq_mul.mp hconj).symm

end SylowIsolation
