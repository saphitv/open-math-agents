import OMAStatements.S_mo_158476

namespace SylowIsolation
open Subgroup
/-- No smaller power of r has the same residue modulo q as an r-power dividing n. -/
def Avoid (n q r : ℕ) : Prop :=
  ∀ a b : ℕ, r ^ a ∣ n → b < a → r ^ b % q ≠ r ^ a % q

axiom centralizes_of_avoid {G : Type*} [Group G] [Finite G] {n q r : ℕ} [Fact q.Prime] [Fact r.Prime]
  (H K : Subgroup G) (hH : IsPGroup q H) (hK : IsPGroup r K) (hn : Nat.card K ∣ n)
  (hab : Avoid n q r) (hHK : H ≤ normalizer (K : Set G)) : H ≤ centralizer (K : Set G)
axiom subgroup_eq_top_of_sylows {G : Type*} [Group G] [Finite G] (H : Subgroup G)
  (h : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → ∃ P : Sylow p G, (P : Subgroup G) ≤ H) : H = ⊤

theorem normalizer_centralizes {G : Type*} [Group G] [Finite G] {n q : ℕ} [Fact q.Prime]
    (P : Sylow q G) (hG : Nat.card G = n)
    (hpab : (P : Subgroup G) ≤ centralizer (P : Set G))
    (hin : ∀ r, r.Prime → r ∣ n → r ≠ q → Avoid n r q) :
    normalizer (P : Set G) ≤ centralizer (P : Set G) := by
  let N := normalizer (P : Set G)
  let C := centralizer (P : Set G)
  have hN : Nat.card N ∣ n := hG ▸ N.card_subgroup_dvd_card
  have hP : (P : Subgroup G) ≤ N := le_normalizer
  have hC : C.comap N.subtype = ⊤ := by
    apply subgroup_eq_top_of_sylows
    intro r hr hrd
    by_cases heq : r = q
    · subst r
      exact ⟨P.subtype hP, fun _ hx ↦ hpab hx⟩
    · let : Fact r.Prime := ⟨hr⟩
      let R : Sylow r N := default
      refine ⟨R, map_le_iff_le_comap.mp ?_⟩
      apply centralizes_of_avoid ((R : Subgroup N).map N.subtype) (P : Subgroup G)
        (R.isPGroup'.map N.subtype) P.isPGroup'
        (hG ▸ (P : Subgroup G).card_subgroup_dvd_card)
        (hin r hr (hrd.trans hN) heq)
      exact map_subtype_le (R : Subgroup N)
  intro x hx
  have hmem : (⟨x, hx⟩ : N) ∈ C.comap N.subtype := hC ▸ mem_top _
  exact hmem

end SylowIsolation
