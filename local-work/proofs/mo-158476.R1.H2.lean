import OMAReductions.R_mo_158476_R1
import Mathlib

namespace SylowIsolation
open Subgroup
/-- No smaller power of r has the same residue modulo q as an r-power dividing n. -/
def Avoid (n q r : ℕ) : Prop :=
  ∀ a b : ℕ, r ^ a ∣ n → b < a → r ^ b % q ≠ r ^ a % q

theorem subgroup_eq_top_of_sylows {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (h : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → ∃ P : Sylow p G, (P : Subgroup G) ≤ H) : H = ⊤ := by
  apply Subgroup.index_eq_one.mp
  by_contra hn
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hP⟩ := h p hp (hd.trans H.index_dvd_card)
  exact P.not_dvd_index (hd.trans (Subgroup.index_dvd_of_le hP))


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

/-- A Sylow subgroup of order q or q² is central if q and every other prime
divisor of the group order satisfy the indicated two residue tests. -/
theorem central_sylow {G : Type*} [Group G] [Finite G] {n q : ℕ} [Fact q.Prime]
    (P : Sylow q G) (hG : Nat.card G = n) (hsize : Nat.card P = q ∨ Nat.card P = q^2)
    (hout : ∀ r, r.Prime → r ∣ n → r ≠ q → Avoid n q r)
    (hin : ∀ r, r.Prime → r ∣ n → r ≠ q → Avoid n r q) :
    (P : Subgroup G) ≤ center G := by
  have hc : IsMulCommutative P := hsize.elim
    (fun h => (isCyclic_of_prime_card h).isMulCommutative)
    (fun h => IsPGroup.isMulCommutative_of_card_eq_prime_sq h)
  have hpab : (P : Subgroup G) ≤ centralizer (P : Set G) := by
    intro x hx y hy
    exact congrArg Subtype.val (hc.is_comm.comm (⟨y,hy⟩ : P) (⟨x,hx⟩ : P))
  have hN := normalizer_centralizes P hG hpab hin
  let K := (MonoidHom.transferSylow P hN).ker
  have hK : ¬ q ∣ Nat.card K := MonoidHom.not_dvd_card_ker_transferSylow P hN
  have hkc := complement_centralizes P K hG hK hout
  have htop := (MonoidHom.ker_transferSylow_isComplement' P hN).sup_eq_top
  change K ⊔ (P : Subgroup G) = ⊤ at htop
  exact centralizer_eq_top_iff_subset.mp (top_le_iff.mp (htop ▸ sup_le hkc hpab))

end SylowIsolation

theorem OMA.solution : OMA.R_mo_158476_R1.H2 := by
  intro G inst fin n q hq P hG hs tests
  have : Fact q.Prime := ⟨hq⟩
  exact SylowIsolation.central_sylow P hG hs
    (fun r hr hd hn => (tests r hr hd hn).1) (fun r hr hd hn => (tests r hr hd hn).2)
