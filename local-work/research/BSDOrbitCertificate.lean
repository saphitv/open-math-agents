import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3

/-! Exact image sizes for cocycles split over a subgroup of index equal to the period. -/

namespace BSDOrbit

/-- The zero fibre is a subgroup containing H. Its left cosets are exactly
the fibres of z, so the range size actually divides the splitting index. -/
theorem range_card_dvd_index {G M : Type*} [Group G] [AddMonoid M]
    (ρ : G → M →+ M) (z : G → M) (hz : ∀ g h, z (g*h) = z g + ρ g (z h))
    (H : Subgroup G) (hH : ∀ h ∈ H, z h = 0) : Nat.card (Set.range z) ∣ H.index := by
  have hone := hH 1 H.one_mem
  let K : Subgroup G := {
    carrier := {g | z g = 0}
    one_mem' := hone
    mul_mem' := by
      intro x y (hx : z x = 0) (hy : z y = 0)
      simp [hz, hx, hy]
    inv_mem' := by
      intro x (hx : z x = 0)
      simpa [hx, hone] using (hz x⁻¹ x).symm }
  have heq (x y : G) : x⁻¹*y ∈ K ↔ z x = z y := by
    change z (x⁻¹*y) = 0 ↔ z x = z y
    constructor
    · intro h
      simpa [h] using (hz x (x⁻¹*y)).symm
    · intro h
      rw [hz, ← h, ← hz, inv_mul_cancel, hone]
  let f : G ⧸ K → Set.range z := Quotient.lift (Set.rangeFactorization z)
    (fun x y h => Subtype.ext ((heq x y).mp (QuotientGroup.leftRel_apply.mp h)))
  have hinj : Function.Injective f := by
    intro u v
    induction u using Quotient.inductionOn with | _ x =>
      induction v using Quotient.inductionOn with | _ y =>
        intro h
        apply Quotient.sound
        exact QuotientGroup.leftRel_apply.mpr ((heq x y).mpr (congrArg Subtype.val h))
  have hsur : Function.Surjective f := by
    rintro ⟨y, g, rfl⟩
    exact ⟨(g : G ⧸ K), rfl⟩
  have hcard : K.index = Nat.card (Set.range z) :=
    Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsur⟩)
  rw [← hcard]
  exact Subgroup.index_dvd_of_le (fun x hx => hH x hx)

end BSDOrbit

namespace BSDOrbit
open CategoryTheory ContinuousCohomology TopRep

theorem translate_representative {k G : Type*} [Ring k] [Group G] [TopologicalSpace k]
    [TopologicalSpace G] [IsTopologicalGroup G] (X : TopRep k G) (z : cocycles X 1)
    (a : X) (ha : Continuous fun g : G => X.ρ g a) :
    ∃ w : cocycles X 1, π X 1 w = π X 1 z ∧ ∀ g,
      ((homogeneousCochains X).iCycles 1 w).1 1 g =
      ((homogeneousCochains X).iCycles 1 z).1 1 g - (X.ρ g a - a) := by
  let K := homogeneousCochains X
  let f : C(G, X) := ⟨fun g => X.ρ g a, ha⟩
  have hmem : f ∈ ((TopRep.resolution' X).X 0).ρ.invariants := by
    intro g
    ext x
    change X.ρ g (X.ρ (g⁻¹ * x) a) = X.ρ x a
    rw [← show X.ρ (g * (g⁻¹ * x)) a = X.ρ g (X.ρ (g⁻¹ * x) a) by rw [map_mul]; rfl,
      mul_inv_cancel_left]
  let b : K.X 0 := ⟨f, hmem⟩
  refine ⟨z - K.toCycles 0 1 b, ?_, ?_⟩
  · rw [map_sub, show π X 1 (K.toCycles 0 1 b) = 0 from
      ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ 0 1) b, sub_zero]
  · intro g
    rw [map_sub, show K.iCycles 1 (K.toCycles 0 1 b) = K.d 0 1 b from
      ConcreteCategory.congr_hom (K.toCycles_i 0 1) b]
    have hd : (K.d 0 1 b).1 1 g = f g - f 1 := by rw [homogeneousCochains.d_apply]; rfl
    change _ - (K.d 0 1 b).1 1 g = _
    rw [hd]
    simp [f]

open WeierstrassCurve

/-- Applied to the Galois representation, orbit maps are continuous because affine
point stabilizers fix both coordinates. This proof follows the merged R3.H4
contribution (BSDContinuousCohomology.elliptic_orbit_continuous). -/
theorem elliptic_orbit_continuous {K : Type*} [Field K] (W : Affine K)
    (p : W.galoisRepresentation) :
    Continuous fun g : Field.absoluteGaloisGroup K => W.galoisRepresentation.ρ g p := by
  classical
  let X := W.galoisRepresentation
  let G := Field.absoluteGaloisGroup K
  let _ : MulAction G X :=
    { smul := fun g q => X.ρ g q
      one_smul := fun q => by
        change X.ρ 1 q = q
        exact DFunLike.congr_fun (map_one X.ρ) q
      mul_smul := fun g h q => by
        change X.ρ (g * h) q = X.ρ g (X.ρ h q)
        exact DFunLike.congr_fun (map_mul X.ρ g h) q }
  let _ : DiscreteTopology X := ⟨rfl⟩
  have hstab (q : X) : IsOpen (MulAction.stabilizer G q : Set G) := by
    change IsOpen {g : G | X.ρ g q = q}
    change Affine.Point (W⁄(AlgebraicClosure K)) at q
    cases q with
    | zero =>
      convert isOpen_univ using 1
      ext g
      simp only [Set.mem_univ, iff_true]
      rfl
    | some x y h =>
      let G₀ := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K
      let A : Set G := (MulAction.stabilizer (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) x : Set G₀)
      let B : Set G := (MulAction.stabilizer (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) y : Set G₀)
      have hA : IsOpen A := stabilizer_isOpen_of_isIntegral (K := K) x
      have hB : IsOpen B := stabilizer_isOpen_of_isIntegral (K := K) y
      convert hA.inter hB using 1
      ext g
      change Affine.Point.map (W' := W) g.toAlgHom (.some x y h) = .some x y h ↔
        g.toAlgHom x = x ∧ g.toAlgHom y = y
      rw [Affine.Point.map_some]
      simp
  let _ : ContinuousSMul G X := (continuousSMul_iff_stabilizer_isOpen (M := G)).2 hstab
  change Continuous fun g : G => g • (p : X)
  exact continuous_id.smul continuous_const

/-- A principal restriction can be made identically zero on the splitting subgroup. -/
theorem vanish_on_principal_restriction {K : Type*} [Field K] (E : Affine K)
    (z : cocycles E.galoisRepresentation 1) (H : Subgroup (Field.absoluteGaloisGroup K))
    (a : E.galoisRepresentation) (h : ∀ g ∈ H,
      ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 g =
        E.galoisRepresentation.ρ g a - a) :
    ∃ w : cocycles E.galoisRepresentation 1,
      π E.galoisRepresentation 1 w = π E.galoisRepresentation 1 z ∧
      ∀ g ∈ H, ((homogeneousCochains E.galoisRepresentation).iCycles 1 w).1 1 g = 0 := by
  obtain ⟨w, hw, htranslate⟩ :=
    translate_representative E.galoisRepresentation z a (elliptic_orbit_continuous E a)
  exact ⟨w, hw, fun g hg => by rw [htranslate, h g hg, sub_self]⟩

end BSDOrbit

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

namespace BSDOrbit

open CategoryTheory ContinuousCohomology TopRep

/-- A splitting subgroup realizes the period if its index equals the period.
No normality of the subgroup is required. -/
theorem optimal_of_splitting {E : WeierstrassCurve.Affine ℚ} (x : E.tateShafarevich)
    (z : cocycles E.galoisRepresentation 1) (hz : π E.galoisRepresentation 1 z = x.val)
    (H : Subgroup (Field.absoluteGaloisGroup ℚ)) (hindex : H.index = addOrderOf x.val)
    (a : E.galoisRepresentation)
    (hsplit : ∀ g ∈ H, ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 g =
      E.galoisRepresentation.ρ g a - a) : optimal x := by
  obtain ⟨w, hw, hvals⟩ := translate_representative _ z a (elliptic_orbit_continuous E a)
  have hclass := hw.trans hz
  refine ⟨w, hclass, Nat.dvd_antisymm ?_ (period_dvd_image hclass)⟩
  rw [← hindex]
  apply range_card_dvd_index (fun g => (E.galoisRepresentation.ρ g).toLinearMap.toAddMonoidHom)
      _ (BSDCompactH1Torsion.representative_mul _ w) H
  intro g hg
  rw [hvals, hsplit g hg, sub_self]

end BSDOrbit

#print axioms BSDOrbit.optimal_of_splitting
#print axioms BSDOrbit.cardinal_witnesses
#print axioms BSDOrbit.atLevel_iff
