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
  L.all fun z => decide (z.1 = q) ||
    (residueCheck n q z.1 z.2 && residueCheck n z.1 q d)

private theorem checks_sound {n q d : ℕ} {L : List (ℕ × ℕ)} (hn : n = factorProduct L)
    (hprime : ∀ z ∈ L, Nat.Prime z.1) (hc : checks n q d L = true) {r : ℕ} (hr : r.Prime) (hd : r ∣ n) (hh : r ≠ q) :
    Avoid n q r ∧ Avoid n r q := by
  simp only [checks, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  obtain ⟨z, hz, hrz⟩ := factor_witness L hr hprime (hn ▸ hd)
  subst r
  obtain ⟨h1,h2⟩ := (hc z hz).resolve_left hh
  exact ⟨residueCheck_sound h1, residueCheck_sound h2⟩

private theorem central_of_checks {G : Type*} [Group G] [Finite G] {n q d : ℕ} [hq : Fact q.Prime]
    (P : Sylow q G) (hG : Nat.card G = n) (hd : d = 1 ∨ d = 2)
    (hdiv : q^d ∣ n) (hnd : ¬ q^(d+1) ∣ n)
    (L : List (ℕ×ℕ)) (hn : n = factorProduct L) (hprime : ∀ z ∈ L, Nat.Prime z.1) (hc : checks n q d L = true) :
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
  · exact fun r hr hv hh => (checks_sound hn hprime hc hr hv hh).1
  · exact fun r hr hv hh => (checks_sound hn hprime hc hr hv hh).2

theorem central_2905807 {G : Type*} [Group G] (hG : Nat.card G = (2905807^2+1)/2)
    (P : Sylow 97 G) : (P : Subgroup G) ≤ center G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; decide)
  have : Fact (Nat.Prime 97) := ⟨by decide⟩
  exact central_of_checks (d := 1) P hG (by decide) (by decide) (by decide)
    [(5, 4), (13, 1), (61, 1), (97, 1), (137, 1), (641, 1)] (by decide) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro z (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num) (by decide)

theorem central_3319597 {G : Type*} [Group G] (hG : Nat.card G = (3319597^2+1)/2)
    (P : Sylow 37 G) : (P : Subgroup G) ≤ center G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; decide)
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  exact central_of_checks (d := 1) P hG (by decide) (by decide) (by decide)
    [(5, 1), (13, 2), (37, 1), (41, 3), (2557, 1)] (by decide) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro z (rfl | rfl | rfl | rfl | rfl) <;> norm_num) (by decide)

theorem central_3456127 {G : Type*} [Group G] (hG : Nat.card G = (3456127^2+1)/2)
    (P : Sylow 37 G) : (P : Subgroup G) ≤ center G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; decide)
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  exact central_of_checks (d := 1) P hG (by decide) (by decide) (by decide)
    [(5, 1), (37, 1), (41, 1), (61, 3), (3469, 1)] (by decide) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro z (rfl | rfl | rfl | rfl | rfl) <;> norm_num) (by decide)

theorem central_3636443 {G : Type*} [Group G] (hG : Nat.card G = (3636443^2+1)/2)
    (P : Sylow 13 G) : (P : Subgroup G) ≤ center G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; decide)
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact central_of_checks (d := 2) P hG (by decide) (by decide) (by decide)
    [(5, 3), (13, 2), (29, 2), (61, 1), (6101, 1)] (by decide) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro z (rfl | rfl | rfl | rfl | rfl) <;> norm_num) (by decide)

private theorem witness_of_central {G : Type*} [Group G] [Finite G] {q : ℕ}
    (hq : q.Prime) (hd : q ∣ Nat.card G) (hc : ∀ P : Sylow q G, (P : Subgroup G) ≤ center G) :
    ∃ q : ℕ, q.Prime ∧ ∃ P : Sylow q G,
      (P : Subgroup G) ≠ ⊥ ∧ (P : Subgroup G).Normal ∧
        ∀ x ∈ (P : Subgroup G), ∀ y ∈ (P : Subgroup G), x * y = y * x := by
  have : Fact q.Prime := ⟨hq⟩
  let P : Sylow q G := default
  refine ⟨q, hq, P, P.ne_bot_of_dvd_card hd, ⟨?_⟩, fun x _ y hy => mem_center_iff.mp (hc P hy) x⟩
  intro x hx g
  rwa [mem_center_iff.mp (hc P hx) g, mul_inv_cancel_right]

/-- The desired conclusion at the four input primes highlighted in the original discussion. -/
theorem four_cases {p : ℕ} (hp : p = 2905807 ∨ p = 3319597 ∨ p = 3456127 ∨ p = 3636443)
    {G : Type*} [Group G] (hG : Nat.card G = (p^2+1)/2) :
    ∃ q : ℕ, q.Prime ∧ ∃ P : Sylow q G,
      (P : Subgroup G) ≠ ⊥ ∧ (P : Subgroup G).Normal ∧
        ∀ x ∈ (P : Subgroup G), ∀ y ∈ (P : Subgroup G), x * y = y * x := by
  rcases hp with rfl | rfl | rfl | rfl <;>
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; decide)
  · exact witness_of_central (by decide : Nat.Prime 97) (by rw [hG]; decide) (central_2905807 hG)
  · exact witness_of_central (by decide : Nat.Prime 37) (by rw [hG]; decide) (central_3319597 hG)
  · exact witness_of_central (by decide : Nat.Prime 37) (by rw [hG]; decide) (central_3456127 hG)
  · exact witness_of_central (by decide : Nat.Prime 13) (by rw [hG]; decide) (central_3636443 hG)

theorem central_241727 {G : Type*} [Group G] (hG : Nat.card G = (241727^2+1)/2)
    (P : Sylow 13 G) : (P : Subgroup G) ≤ center G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; decide)
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact central_of_checks (d := 1) P hG (by decide) (by decide) (by decide)
    [(5, 1), (13, 1), (17, 1), (29, 1), (37, 1), (41, 1), (601, 1)] (by decide) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro z (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num) (by decide)

theorem central_2352787 {G : Type*} [Group G] (hG : Nat.card G = (2352787^2+1)/2)
    (P : Sylow 5 G) : (P : Subgroup G) ≤ center G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; decide)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact central_of_checks (d := 1) P hG (by decide) (by decide) (by decide)
    [(5, 1), (13, 1), (17, 2), (29, 1), (37, 1), (353, 1), (389, 1)] (by decide) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro z (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num) (by decide)

theorem central_3319597_also {G : Type*} [Group G] (hG : Nat.card G = (3319597^2+1)/2)
    (P : Sylow 13 G) : (P : Subgroup G) ≤ center G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; decide)
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact central_of_checks (d := 2) P hG (by decide) (by decide) (by decide)
    [(5, 1), (13, 2), (37, 1), (41, 3), (2557, 1)] (by decide) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro z (rfl | rfl | rfl | rfl | rfl) <;> norm_num) (by decide)

theorem central_4184857 {G : Type*} [Group G] (hG : Nat.card G = (4184857^2+1)/2)
    (P : Sylow 53 G) : (P : Subgroup G) ≤ center G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; decide)
  have : Fact (Nat.Prime 53) := ⟨by decide⟩
  exact central_of_checks (d := 1) P hG (by decide) (by decide) (by decide)
    [(5, 2), (29, 2), (53, 1), (113, 1), (197, 1), (353, 1)] (by decide) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro z (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num) (by decide)

theorem central_12553637 {G : Type*} [Group G] (hG : Nat.card G = (12553637^2+1)/2)
    (P : Sylow 5 G) : (P : Subgroup G) ≤ center G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; decide)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact central_of_checks (d := 1) P hG (by decide) (by decide) (by decide)
    [(5, 1), (13, 1), (17, 1), (73, 1), (113, 3), (677, 1)] (by decide) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro z (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num) (by decide)

theorem central_13525153 {G : Type*} [Group G] (hG : Nat.card G = (13525153^2+1)/2)
    (P : Sylow 17 G) : (P : Subgroup G) ≤ center G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; decide)
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact central_of_checks (d := 1) P hG (by decide) (by decide) (by decide)
    [(5, 1), (13, 1), (17, 1), (29, 1), (41, 1), (53, 1), (61, 2), (353, 1)] (by decide) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro z (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num) (by decide)

theorem central_17852707 {G : Type*} [Group G] (hG : Nat.card G = (17852707^2+1)/2)
    (P : Sylow 73 G) : (P : Subgroup G) ≤ center G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; decide)
  have : Fact (Nat.Prime 73) := ⟨by decide⟩
  exact central_of_checks (d := 1) P hG (by decide) (by decide) (by decide)
    [(5, 2), (17, 1), (29, 2), (73, 1), (109, 1), (137, 1), (409, 1)] (by decide) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro z (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num) (by decide)

theorem central_18975991 {G : Type*} [Group G] (hG : Nat.card G = (18975991^2+1)/2)
    (P : Sylow 61 G) : (P : Subgroup G) ≤ center G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; decide)
  have : Fact (Nat.Prime 61) := ⟨by decide⟩
  exact central_of_checks (d := 1) P hG (by decide) (by decide) (by decide)
    [(13, 1), (17, 3), (53, 1), (61, 1), (89, 1), (97, 1), (101, 1)] (by decide) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro z (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num) (by decide)

theorem central_19838333 {G : Type*} [Group G] (hG : Nat.card G = (19838333^2+1)/2)
    (P : Sylow 13 G) : (P : Subgroup G) ≤ center G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; decide)
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact central_of_checks (d := 2) P hG (by decide) (by decide) (by decide)
    [(5, 1), (13, 2), (17, 1), (37, 1), (41, 1), (89, 1), (241, 1), (421, 1)] (by decide) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro z (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num) (by decide)

theorem exception_primes : Nat.Prime 241727 ∧ Nat.Prime 2352787 ∧ Nat.Prime 2905807 ∧ Nat.Prime 3319597 ∧ Nat.Prime 3456127 ∧ Nat.Prime 3636443 ∧ Nat.Prime 4184857 ∧ Nat.Prime 12553637 ∧ Nat.Prime 13525153 ∧ Nat.Prime 17852707 ∧ Nat.Prime 18975991 ∧ Nat.Prime 19838333 := by
  norm_num

#print axioms central_241727
#print axioms central_2352787
#print axioms central_3319597_also
#print axioms central_4184857
#print axioms central_12553637
#print axioms central_13525153
#print axioms central_17852707
#print axioms central_18975991
#print axioms central_19838333
#print axioms exception_primes
#print axioms central_sylow
#print axioms four_cases
#print axioms central_2905807
#print axioms central_3319597
#print axioms central_3456127
#print axioms central_3636443

end SylowIsolation
