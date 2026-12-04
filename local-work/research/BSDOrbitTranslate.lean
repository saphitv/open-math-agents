import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3

/-! Translate a continuous cocycle by a principal cocycle. -/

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
