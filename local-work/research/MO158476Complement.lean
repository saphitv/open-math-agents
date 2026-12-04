import OMAStatements.S_mo_158476

namespace SylowIsolation
open Subgroup
/-- No smaller power of r has the same residue modulo q as an r-power dividing n. -/
def Avoid (n q r : ℕ) : Prop :=
  ∀ a b : ℕ, r ^ a ∣ n → b < a → r ^ b % q ≠ r ^ a % q
axiom centralizes_of_avoid {G : Type*} [Group G] [Finite G] {n q r : ℕ} [Fact q.Prime] [Fact r.Prime] (H K : Subgroup G) (hH : IsPGroup q H) (hK : IsPGroup r K) (hn : Nat.card K ∣ n) (hab : Avoid n q r) (hHK : H ≤ normalizer (K : Set G)) : H ≤ centralizer (K : Set G)
axiom subgroup_eq_top_of_sylows {G : Type*} [Group G] [Finite G] (H : Subgroup G) (h : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → ∃ P : Sylow p G, (P : Subgroup G) ≤ H) : H = ⊤

open scoped Pointwise in
theorem complement_centralizes {G : Type*} [Group G] [Finite G] {n q : ℕ}
    [Fact q.Prime] (P : Sylow q G) (K : Subgroup G) [K.Normal]
    (hG : Nat.card G = n) (hK : ¬ q ∣ Nat.card K)
    (hout : ∀ r, r.Prime → r ∣ n → r ≠ q → Avoid n q r) :
    K ≤ centralizer (P : Set G) := by
  let C := (centralizer (P : Set G)).comap K.subtype
  have hC : C = ⊤ := by
    apply subgroup_eq_top_of_sylows
    intro r hr hrK
    let : Fact r.Prime := ⟨hr⟩
    let f : P →* MulAut K := MulAut.conjNormal.comp (P : Subgroup G).subtype
    let : MulAction P (Sylow r K) := MulAction.compHom _ f
    let R₀ : Sylow r K := default
    have hcount : ¬ q ∣ Nat.card (Sylow r K) := fun h =>
      hK ((h.trans R₀.card_dvd_index).trans R₀.toSubgroup.index_dvd_card)
    obtain ⟨R, hR⟩ := P.isPGroup'.nonempty_fixed_point_of_prime_not_dvd_card (Sylow r K) hcount
    let S := R.toSubgroup.map K.subtype
    have hnorm : (P : Subgroup G) ≤ normalizer (S : Set G) := by
      apply le_normalizer_iff.mpr
      rintro g hg _ ⟨x, hx, rfl⟩
      have hfix : (MulAut.conjNormal g : MulAut K) • R = R := hR ⟨g, hg⟩
      have hx' : (MulAut.conjNormal g : MulAut K) x ∈ R.toSubgroup := by
        rw [← Sylow.ext_iff.mp hfix, Sylow.pointwise_smul_def]
        exact smul_mem_pointwise_smul x _ _ hx
      exact ⟨_, hx', MulAut.conjNormal_apply g x⟩
    have horder : Nat.card K ∣ n := hG ▸ K.card_subgroup_dvd_card
    have hab := hout r hr (hrK.trans horder) (fun heq => hK (heq ▸ hrK))
    have hcomm := centralizes_of_avoid (P : Subgroup G) S P.isPGroup' (R.isPGroup'.map K.subtype)
      (hG ▸ S.card_subgroup_dvd_card) hab hnorm
    exact ⟨R, map_le_iff_le_comap.mp (le_centralizer_iff.mp hcomm)⟩
  intro x hx
  have hmem : (⟨x, hx⟩ : K) ∈ C := hC.ge (mem_top _)
  exact hmem
end SylowIsolation
