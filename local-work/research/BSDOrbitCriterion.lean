import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3

/-! Exact cardinality witnesses in the project’s dyadic cohomology criterion. -/

namespace BSDOrbit

open CategoryTheory ContinuousCohomology TopRep

variable {E : WeierstrassCurve.Affine ℚ}

/-- The normalized inhomogeneous cocycle image used in the project statement. -/
def values (z : cocycles E.galoisRepresentation 1) :=
  Set.range (((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1)

def hasWitness (m : ℕ) (x : E.tateShafarevich) : Prop :=
  ∃ z : cocycles E.galoisRepresentation 1,
    π E.galoisRepresentation 1 z = x.val ∧ ¬ m ∣ Nat.card (values z)

/-- A representative attaining the period as its exact image size. -/
def optimal (x : E.tateShafarevich) : Prop :=
  ∃ z : cocycles E.galoisRepresentation 1,
    π E.galoisRepresentation 1 z = x.val ∧ Nat.card (values z) = addOrderOf x.val

theorem period_dvd_image {x : E.tateShafarevich} {z : cocycles E.galoisRepresentation 1}
    (hz : π E.galoisRepresentation 1 z = x.val) :
    addOrderOf x.val ∣ Nat.card (values z) := by
  classical
  by_cases h : (values z).Finite
  · exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      (hz ▸ BSDCompactH1Torsion.card_range_annihilates E.galoisRepresentation z h)
  · have : Infinite (values z) := Set.Infinite.to_subtype h
    simp [Nat.card_eq_zero_of_infinite]

theorem witness_iff {x : E.tateShafarevich} (h : optimal x) (m : ℕ) :
    hasWitness m x ↔ ¬ m ∣ addOrderOf x.val := by
  constructor
  · rintro ⟨z, hz, hnd⟩ hdiv
    exact hnd (hdiv.trans (period_dvd_image hz))
  · intro hn
    obtain ⟨z, hz, hcard⟩ := h
    exact ⟨z, hz, hcard ▸ hn⟩

theorem prime_power_witness_iff {p n : ℕ} (hp : p.Prime) {x : E.tateShafarevich}
    (hx : p^(n+1) • x = 0) (h : optimal x) :
    hasWitness (p^(n+1)) x ↔ p^n • x = 0 := by
  rw [witness_iff h]
  have scal (m : ℕ) : m • x = 0 ↔ m • x.val = 0 := by
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((scal _).mp hx)
  obtain ⟨j, hj, he⟩ := (Nat.dvd_prime_pow hp).mp hd
  rw [scal, ← addOrderOf_dvd_iff_nsmul_eq_zero, he]
  simp only [Nat.pow_dvd_pow_iff_le_right hp.one_lt]
  omega

/-- Exact count at a fixed dyadic level under the period-realization hypothesis. -/
theorem cardinal_witnesses {n : ℕ} (h : ∀ x : E.tateShafarevich, 2^(n+1) • x = 0 → optimal x) :
    Nat.card {x : E.tateShafarevich // 2^(n+1) • x = 0 ∧ hasWitness (2^(n+1)) x} =
      Nat.card {x : E.tateShafarevich // 2^n • x = 0} := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro x
  constructor
  · rintro ⟨hx, hw⟩
    exact (prime_power_witness_iff Nat.prime_two hx (h x hx)).mp hw
  · intro hx
    have hx' : 2^(n+1) • x = 0 := by rw [pow_succ', mul_smul, hx, smul_zero]
    exact ⟨hx', (prime_power_witness_iff Nat.prime_two hx' (h x hx')).mpr hx⟩

/-- The project's strict-majority test at one fixed level. -/
def atLevel (E : WeierstrassCurve.Affine ℚ) (n : ℕ) : Prop :=
  ∃ S : Finset {x : E.tateShafarevich // (2^(n+1) : ℕ) • x = 0},
    Nat.card {x : E.tateShafarevich // (2^(n+1) : ℕ) • x = 0} < 2*S.card ∧
    ∀ x ∈ S, hasWitness (2^(n+1)) x.val

theorem atLevel_iff {n : ℕ} (hf : {x : E.tateShafarevich | (2^(n+1) : ℕ) • x = 0}.Finite)
    (h : ∀ x : E.tateShafarevich, (2^(n+1) : ℕ) • x = 0 → optimal x) :
    atLevel E n ↔ ∀ x : E.tateShafarevich, (2^(n+1) : ℕ) • x = 0 → (2^n : ℕ) • x = 0 := by
  constructor
  · rintro ⟨S, hsize, hS⟩
    exact OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3.all_low_of_majority hf S hsize
      (fun x hx => (prime_power_witness_iff Nat.prime_two x.property (h _ x.property)).mp (hS x hx))
  · intro hstationary
    classical
    let L := {x : E.tateShafarevich // (2^(n+1) : ℕ) • x = 0}
    let : Fintype L := hf.fintype
    have : Nonempty L := ⟨⟨0, by simp⟩⟩
    have hpos : 0 < Fintype.card L := Fintype.card_pos
    refine ⟨(Finset.univ : Finset L), ?_, fun x _ => ?_⟩
    · change Nat.card L < 2 * (Finset.univ : Finset L).card
      rw [Nat.card_eq_fintype_card, Finset.card_univ]
      omega
    · exact (prime_power_witness_iff Nat.prime_two x.property (h _ x.property)).mpr
        (hstationary _ x.property)

end BSDOrbit
