import OMAStatements.S_mo_158476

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
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hP⟩ := h p hp (hd.trans H.index_dvd_card)
  exact P.not_dvd_index (hd.trans (Subgroup.index_dvd_of_le hP))

axiom normalizer_centralizes {G : Type*} [Group G] [Finite G] {n q : ℕ} [Fact q.Prime] (P : Sylow q G) (hG : Nat.card G = n) (hpab : (P : Subgroup G) ≤ centralizer (P : Set G)) (hin : ∀ r, r.Prime → r ∣ n → r ≠ q → Avoid n r q) : normalizer (P : Set G) ≤ centralizer (P : Set G)
axiom complement_centralizes {G : Type*} [Group G] [Finite G] {n q : ℕ} [Fact q.Prime] (P : Sylow q G) (K : Subgroup G) [K.Normal] (hG : Nat.card G = n) (hK : ¬ q ∣ Nat.card K) (hout : ∀ r, r.Prime → r ∣ n → r ≠ q → Avoid n q r) : K ≤ centralizer (P : Set G)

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

private def residueCheck (n q r e : ℕ) : Bool :=
  decide (¬ r ^ (e+1) ∣ n) &&
    (List.range (e+1)).all fun a => (List.range a).all fun b => decide (r^b % q ≠ r^a % q)

private theorem residueCheck_sound {n q r e : ℕ} (h : residueCheck n q r e = true) :
    Avoid n q r := by
  simp only [residueCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  intro a b ha hb
  exact h.2 a (by
    by_contra! hl
    exact h.1 ((pow_dvd_pow r hl).trans ha)) b hb

private def factorProduct (L : List (ℕ × ℕ)) := (L.map fun x => x.1^x.2).prod

private lemma factor_witness (L : List (ℕ × ℕ)) {r : ℕ} (hr : r.Prime)
    (hprime : ∀ z ∈ L, Nat.Prime z.1) (h : r ∣ factorProduct L) : ∃ z ∈ L, r = z.1 := by
  induction L with
  | nil => exact (hr.not_dvd_one h).elim
  | cons a l ih =>
    change r ∣ a.1^a.2 * factorProduct l at h
    rcases hr.dvd_mul.mp h with h | h
    · exact ⟨a, List.mem_cons_self, (Nat.prime_dvd_prime_iff_eq hr (hprime a List.mem_cons_self)).mp (hr.dvd_of_dvd_pow h)⟩
    · obtain ⟨b,hb,hbr⟩ := ih (fun z hz => hprime z (List.mem_cons_of_mem _ hz)) h
      exact ⟨b, List.mem_cons_of_mem _ hb, hbr⟩

/-- A finite arithmetic certificate for the pair of power residue tests. -/
private def checks (n q d : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  L.all fun z => decide z.1.Prime && (decide (z.1 = q) ||
    (residueCheck n q z.1 z.2 && residueCheck n z.1 q d))

private theorem checks_sound {n q d : ℕ} {L : List (ℕ × ℕ)} (hn : n = factorProduct L)
    (hc : checks n q d L = true) {r : ℕ} (hr : r.Prime) (hd : r ∣ n) (hh : r ≠ q) :
    Avoid n q r ∧ Avoid n r q := by
  simp only [checks, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  obtain ⟨z, hz, hrz⟩ := factor_witness L hr (fun z hz => (hc z hz).1) (hn ▸ hd)
  subst r
  obtain ⟨h1,h2⟩ := (hc z hz).2.resolve_left hh
  exact ⟨residueCheck_sound h1, residueCheck_sound h2⟩

private theorem central_of_checks {G : Type*} [Group G] [Finite G] {n q d : ℕ} [hq : Fact q.Prime]
    (P : Sylow q G) (hG : Nat.card G = n) (hd : d = 1 ∨ d = 2)
    (hdiv : q^d ∣ n) (hnd : ¬ q^(d+1) ∣ n)
    (L : List (ℕ×ℕ)) (hn : n = factorProduct L) (hc : checks n q d L = true) :
    (P : Subgroup G) ≤ center G := by
  have hn0 : n ≠ 0 := hG ▸ Nat.card_pos.ne'
  have heq : n.factorization q = d := by
    have h1 := (hq.out.pow_dvd_iff_le_factorization hn0).mp hdiv
    have h2 := mt (hq.out.pow_dvd_iff_le_factorization hn0).mpr hnd
    omega
  have hs := P.card_eq_multiplicity
  rw [hG,heq] at hs
  apply central_sylow P hG
  · rcases hd with rfl | rfl
    · exact Or.inl (by simpa using hs)
    · exact Or.inr hs
  · exact fun r hr hv hh => (checks_sound hn hc hr hv hh).1
  · exact fun r hr hv hh => (checks_sound hn hc hr hv hh).2

theorem central_2905807 {G : Type*} [Group G] (hG : Nat.card G = (2905807^2+1)/2)
    (P : Sylow 97 G) : (P : Subgroup G) ≤ center G := by
  haveI : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; decide)
  haveI : Fact (Nat.Prime 97) := ⟨by decide⟩
  exact central_of_checks (d := 1) P hG (by decide) (by decide) (by decide)
    [(5, 4), (13, 1), (61, 1), (97, 1), (137, 1), (641, 1)] (by decide) (by decide)

theorem central_3319597 {G : Type*} [Group G] (hG : Nat.card G = (3319597^2+1)/2)
    (P : Sylow 37 G) : (P : Subgroup G) ≤ center G := by
  haveI : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; decide)
  haveI : Fact (Nat.Prime 37) := ⟨by decide⟩
  exact central_of_checks (d := 1) P hG (by decide) (by decide) (by decide)
    [(5, 1), (13, 2), (37, 1), (41, 3), (2557, 1)] (by decide) (by decide)

theorem central_3456127 {G : Type*} [Group G] (hG : Nat.card G = (3456127^2+1)/2)
    (P : Sylow 37 G) : (P : Subgroup G) ≤ center G := by
  haveI : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; decide)
  haveI : Fact (Nat.Prime 37) := ⟨by decide⟩
  exact central_of_checks (d := 1) P hG (by decide) (by decide) (by decide)
    [(5, 1), (37, 1), (41, 1), (61, 3), (3469, 1)] (by decide) (by decide)

theorem central_3636443 {G : Type*} [Group G] (hG : Nat.card G = (3636443^2+1)/2)
    (P : Sylow 13 G) : (P : Subgroup G) ≤ center G := by
  haveI : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; decide)
  haveI : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact central_of_checks (d := 2) P hG (by decide) (by decide) (by decide)
    [(5, 3), (13, 2), (29, 2), (61, 1), (6101, 1)] (by decide) (by decide)

#print axioms central_sylow
#print axioms central_2905807
#print axioms central_3319597
#print axioms central_3456127
#print axioms central_3636443

end SylowIsolation
