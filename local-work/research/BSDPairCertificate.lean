import Mathlib
import FormalConjecturesForMathlib.AlgebraicGeometry.EllipticCurve.TateShafarevich

namespace BSDPairCertificate

/-- The class of an integer divided by the modulus in the rational circle. -/
noncomputable def residueToCircle (n : ℕ) [NeZero n] : ZMod n →+ AddCircle (1 : ℚ) :=
  ZMod.lift n ⟨AddMonoidHom.mk' (fun j ↦ ↑(j / n : ℚ)) (by simp [add_div]),
    by simp⟩

theorem residueToCircle_natCast (n j : ℕ) [NeZero n] :
    residueToCircle n (j : ZMod n) = ↑(j / n : ℚ) := by
  have h (i : ℤ) : residueToCircle n (i : ZMod n) = ↑(i / n : ℚ) := by
    simp [residueToCircle]
  simpa using h j

theorem residueToCircle_injective (n : ℕ) [NeZero n] :
    Function.Injective (residueToCircle n) := by
  have hval (j : ZMod n) : residueToCircle n j = ↑(j.val / n : ℚ) := by
    rw [← residueToCircle_natCast, ZMod.natCast_zmod_val]
  intro x y hxy
  have hn : (0 : ℚ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  rwa [hval, hval, AddCircle.coe_eq_coe_iff_of_mem_Ico,
    div_left_inj' hn.ne', Nat.cast_inj, (ZMod.val_injective n).eq_iff] at hxy <;>
    exact ⟨by positivity, by simpa only [zero_add, div_lt_one hn, Nat.cast_lt] using ZMod.val_lt _⟩

/-- The subgroup of the rational circle killed by a positive integer is cyclic of that order. -/
noncomputable def circleTorsionEquiv (n : ℕ) [NeZero n] :
    AddSubgroup.torsionBy (AddCircle (1 : ℚ)) n ≃+ ZMod n := by
  let f := (residueToCircle n).codRestrict (AddSubgroup.torsionBy (AddCircle (1 : ℚ)) n)
    (fun j ↦ AddSubgroup.torsionBy.nsmul_iff.mpr (by rw [← map_nsmul]; simp))
  refine (AddEquiv.ofBijective f ⟨fun a b hab ↦ residueToCircle_injective n (congrArg Subtype.val hab),
    fun u ↦ ?_⟩).symm
  obtain ⟨m, _, hm⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos n)).mp
    (AddSubgroup.torsionBy.nsmul_iff.mp u.property)
  refine ⟨(m : ZMod n), Subtype.ext ?_⟩
  change residueToCircle n (m : ZMod n) = _
  simpa only [residueToCircle_natCast, mul_one] using hm

variable {A : Type*} [AddCommGroup A]

/-- Pairing against a class killed by the modulus gives a character on the entire group. -/
noncomputable def pairingCharacter {n : ℕ} [NeZero n]
    (B : A →+ A →+ AddCircle (1 : ℚ)) (y : A) (hy : n • y = 0) : A →+ ZMod n :=
  (circleTorsionEquiv n).toAddMonoidHom.comp <|
    (B.flip y).codRestrict _ (fun x ↦ AddSubgroup.torsionBy.nsmul_iff.mpr (by
      change n • B x y = 0
      rw [← map_nsmul, hy, map_zero]))

@[simp] theorem pairingCharacter_eq_zero_iff {n : ℕ} [NeZero n]
    (B : A →+ A →+ AddCircle (1 : ℚ)) (y : A) (hy : n • y = 0) (x : A) :
    pairingCharacter B y hy x = 0 ↔ B x y = 0 := by
  change circleTorsionEquiv n ⟨B x y, _⟩ = 0 ↔ _
  rw [map_eq_zero_iff _ (circleTorsionEquiv n).injective]
  exact Subtype.ext_iff
end BSDPairCertificate

namespace BSDPairCertificate

open scoped BigOperators

variable {A : Type*} [AddCommGroup A] {d r : ℕ}

/-- The rows are the characters and the columns are the proposed generators. -/
def evaluationMatrix (χ : Fin r → A →+ ZMod 2) (v : Fin d → A) :
    Matrix (Fin r) (Fin d) (ZMod 2) := fun j i => χ j (v i)

/-- Every class killed by doubling has an expansion with binary coefficients. -/
def SpansTwoTorsion (v : Fin d → A) : Prop :=
  ∀ x : A, 2 • x = 0 → ∃ b : Fin d → ZMod 2, x = ∑ i, (b i).val • v i

theorem evaluationMatrix_mulVec (χ : Fin r → A →+ ZMod 2) (v : Fin d → A)
    (b : Fin d → ZMod 2) (j : Fin r) :
    (evaluationMatrix χ v).mulVec b j = χ j (∑ i, (b i).val • v i) := by
  simp [evaluationMatrix, Matrix.mulVec, dotProduct, map_nsmul, nsmul_eq_mul, mul_comm]

/-- Full column rank allows any nonzero class killed by doubling to be detected. -/
theorem detects_of_mulVec_injective (χ : Fin r → A →+ ZMod 2) (v : Fin d → A)
    (span : SpansTwoTorsion v) (hinj : Function.Injective (evaluationMatrix χ v).mulVec)
    {x : A} (hx : 2 • x = 0) (hne : x ≠ 0) : ∃ j, χ j x ≠ 0 := by
  by_contra! hall
  obtain ⟨b, hb⟩ := span x hx
  have hzero : (evaluationMatrix χ v).mulVec b = (evaluationMatrix χ v).mulVec 0 := by
    funext j
    rw [evaluationMatrix_mulVec, ← hb, hall, Matrix.mulVec_zero]
    rfl
  have hbzero := hinj hzero
  exact hne (by simpa [hbzero] using hb)

/-- A computable sufficient condition when the matrix is square. -/
theorem detects_of_det_ne_zero (χ : Fin d → A →+ ZMod 2) (v : Fin d → A)
    (span : SpansTwoTorsion v) (hdet : (evaluationMatrix χ v).det ≠ 0)
    {x : A} (hx : 2 • x = 0) (hne : x ≠ 0) : ∃ j, χ j x ≠ 0 :=
  detects_of_mulVec_injective χ v span (Matrix.mulVec_injective_of_det_ne_zero hdet) hx hne

end BSDPairCertificate

namespace BSDPairCertificate

variable {A : Type*} [AddCommGroup A]

/-- If order-two classes are visible to binary characters, no class has order four
or any larger power of two. No assumption of finiteness is needed. -/
theorem no_higher_two_power
    (detect : ∀ x : A, (2 : ℕ) • x = 0 → x ≠ 0 → ∃ χ : A →+ ZMod 2, χ x ≠ 0)
    (m : ℕ) (x : A) (hx : (2^m : ℕ) • x = 0) : (2 : ℕ) • x = 0 := by
  induction m generalizing x with
  | zero => simpa using congrArg (fun t : A => (2 : ℕ) • t) hx
  | succ m ih =>
    have h : (2 : ℕ) • ((2 : ℕ) • x) = 0 := ih (2 • x) (by rwa [← mul_smul, ← pow_succ])
    by_contra hn
    obtain ⟨χ, hχ⟩ := detect _ h hn
    exact hχ (by simp [nsmul_eq_mul, show (2 : ZMod 2) = 0 from rfl])

/-- Characters of a fixed modulus N detect every nonzero p-torsion class if and
only if the p*N layer contributes nothing beyond the N layer. -/
theorem fixed_modulus_detection_iff (p N : ℕ) [NeZero N] :
    (∀ x : A, p • x = 0 → x ≠ 0 → ∃ χ : A →+ ZMod N, χ x ≠ 0) ↔
      (∀ y : A, (p * N) • y = 0 → N • y = 0) := by
  constructor
  · intro detect y hy
    by_contra hn
    obtain ⟨χ, hc⟩ := detect _ (by simpa only [mul_smul] using hy) hn
    exact hc (by simp [map_nsmul, nsmul_eq_mul])
  · intro bounded x hx hn
    let mult : A →+ A := N • AddMonoidHom.id A
    let q := QuotientAddGroup.mk' mult.range
    have qmult (y : A) : q (N • y) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (AddMonoidHom.mem_range.mpr ⟨y, rfl⟩)
    have qx : q x ≠ 0 := by
      intro hz
      obtain ⟨y, hy⟩ := AddMonoidHom.mem_range.mp ((QuotientAddGroup.eq_zero_iff _).mp hz)
      change N • y = x at hy
      have h4 : (p * N) • y = 0 := by
        rw [mul_smul, hy, hx]
      exact hn (hy.symm.trans (bounded y h4))
    obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero qx
    let f : A →+ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) N :=
      (c.comp q).codRestrict _ (fun a => AddSubgroup.torsionBy.nsmul_iff.mpr (by
        change N • c (q a) = 0
        rw [← map_nsmul, ← map_nsmul, qmult, map_zero]))
    refine ⟨(circleTorsionEquiv N).toAddMonoidHom.comp f, ?_⟩
    intro hz
    change circleTorsionEquiv N (f x) = 0 at hz
    have hfx := (map_eq_zero_iff _ (circleTorsionEquiv N).injective).mp hz
    exact hc (congrArg Subtype.val hfx)

/-- For a finite first layer, allowing a different modulus for each class is
equivalent to stabilization at a single finite level for the whole group. -/
theorem detection_iff_layer_stabilizes
    (finite_two : {x : A | (2 : ℕ) • x = 0}.Finite) :
    (∀ x : A, (2 : ℕ) • x = 0 → x ≠ 0 →
      ∃ k : ℕ, ∃ χ : A →+ ZMod (2^k), χ x ≠ 0) ↔
    ∃ k : ℕ, ∀ y : A, (2^(k+1) : ℕ) • y = 0 → (2^k : ℕ) • y = 0 := by
  classical
  constructor
  · intro detect
    let T := {x : A // (2 : ℕ) • x = 0 ∧ x ≠ 0}
    have : Finite T := finite_two.subset
      (fun _ hx => hx.1 : {x : A | (2 : ℕ) • x = 0 ∧ x ≠ 0} ⊆ _)
    let _ := Fintype.ofFinite T
    choose k χ witnesses using fun i : T => detect i.val i.property.1 i.property.2
    let K := Finset.univ.sup k
    refine ⟨K, ?_⟩
    intro y hy
    by_contra hn
    let i : T := ⟨(2^K : ℕ) • y, by rwa [← mul_smul, ← pow_succ'], hn⟩
    have hle : k i ≤ K := Finset.le_sup (Finset.mem_univ i)
    obtain ⟨d, hd⟩ := pow_dvd_pow (2 : ℕ) hle
    apply witnesses i
    change χ i ((2^K : ℕ) • y) = 0
    rw [map_nsmul, nsmul_eq_mul, hd, Nat.cast_mul]
    simp only [ZMod.natCast_self, zero_mul]
  · rintro ⟨k, stable⟩ x hx hn
    apply Exists.intro k
    apply (fixed_modulus_detection_iff 2 (2^k)).2 _ x hx hn
    simpa only [pow_succ'] using stable

theorem binary_detection_iff :
    (∀ x : A, (2 : ℕ) • x = 0 → x ≠ 0 → ∃ χ : A →+ ZMod 2, χ x ≠ 0) ↔
      (∀ y : A, (4 : ℕ) • y = 0 → (2 : ℕ) • y = 0) :=
  fixed_modulus_detection_iff 2 2

theorem detects_of_pairing_matrix {d : ℕ} (B : A →+ A →+ AddCircle (1 : ℚ))
    (v y : Fin d → A) (hy : ∀ j, (2 : ℕ) • y j = 0)
    (spans : SpansTwoTorsion v)
    (det : (evaluationMatrix (fun j => pairingCharacter B (y j) (hy j)) v).det ≠ 0)
    (x : A) (hx : (2 : ℕ) • x = 0) (hn : x ≠ 0) : ∃ χ : A →+ ZMod 2, χ x ≠ 0 := by
  obtain ⟨j, hj⟩ := detects_of_det_ne_zero _ v spans det hx hn
  exact ⟨pairingCharacter B (y j) (hy j), hj⟩

/-- The arithmetic input for the two-generator case: just the table of vanishing
pairings and the fact that the two classes span the first layer. -/
theorem detects_of_pairing_plane (B : A →+ A →+ AddCircle (1 : ℚ)) (v : Fin 2 → A)
    (hv : ∀ i, (2 : ℕ) • v i = 0) (spans : SpansTwoTorsion v)
    (table : ∀ i j, B (v i) (v j) = 0 ↔ i = j)
    (x : A) (hx : (2 : ℕ) • x = 0) (hn : x ≠ 0) : ∃ χ : A →+ ZMod 2, χ x ≠ 0 := by
  apply detects_of_pairing_matrix B v v hv spans _ x hx hn
  have entry (i j : Fin 2) :
      pairingCharacter B (v j) (hv j) (v i) = if i = j then 0 else 1 := by
    split_ifs with h
    · exact (pairingCharacter_eq_zero_iff ..).2 ((table i j).2 h)
    · have ht : ∀ u : ZMod 2, u ≠ 0 → u = 1 := by decide
      exact ht _ (fun hz => h ((table i j).1 ((pairingCharacter_eq_zero_iff ..).1 hz)))
  simp [Matrix.det_fin_two, evaluationMatrix, entry]

/-- The concrete congruent-number curve used in Zhang's two-descent example. -/
def curve17 : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -(17^2), 0⟩

instance : curve17.IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, curve17]

theorem curve17_has_two_torsion : ∃ P : curve17.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0 := by
  have hp : curve17.Nonsingular 0 0 := by
    norm_num [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff,
      curve17]
  refine ⟨.some 0 0 hp, WeierstrassCurve.Affine.Point.some_ne_zero hp, ?_⟩
  rw [two_nsmul]
  apply WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
  simp [WeierstrassCurve.Affine.negY, curve17]

/-- Finite arithmetic in the one-prime specialization of Zhang, Theorem 3.2. -/
theorem zhang17_arithmetic : Nat.Prime 17 ∧ 17 % 8 = 1 ∧
    (17 : ℤ) = 2 * (-3)^2 - 1^2 ∧ (-3 : ℤ) % 4 = 17 % 4 ∧
    IsSquare (2 : ZMod 17) ∧ IsSquare (-1 : ZMod 17) ∧ ¬ IsSquare (3 : ZMod 17) := by
  decide

/-- The descent data in this implication come from the published arithmetic
calculation; the character on the entire Sha group is constructed in Lean. -/
theorem curve17_detector_of_descent
    (B : curve17.tateShafarevich →+ curve17.tateShafarevich →+ AddCircle (1 : ℚ))
    (v : Fin 2 → curve17.tateShafarevich) (hv : ∀ i, (2 : ℕ) • v i = 0)
    (spans : SpansTwoTorsion v) (table : ∀ i j, B (v i) (v j) = 0 ↔ i = j)
    (x : curve17.tateShafarevich) (hx : (2 : ℕ) • x = 0) (hn : x ≠ 0) :
    ∃ k : ℕ, ∃ χ : curve17.tateShafarevich →+ ZMod (2^k), χ x ≠ 0 := by
  exact ⟨1, detects_of_pairing_plane B v hv spans table x hx hn⟩

/-- A single arithmetic fact from descent suffices to apply the criterion to E₁₇. -/
theorem curve17_detector_of_four
    (h4 : ∀ y : curve17.tateShafarevich, (4 : ℕ) • y = 0 → (2 : ℕ) • y = 0)
    (x : curve17.tateShafarevich) (hx : (2 : ℕ) • x = 0) (hn : x ≠ 0) :
    ∃ χ : curve17.tateShafarevich →+ ZMod 2, χ x ≠ 0 :=
  binary_detection_iff.mpr h4 x hx hn

end BSDPairCertificate

#print axioms BSDPairCertificate.detection_iff_layer_stabilizes
#print axioms BSDPairCertificate.curve17_detector_of_four

#print axioms BSDPairCertificate.no_higher_two_power
#print axioms BSDPairCertificate.curve17_has_two_torsion
#print axioms BSDPairCertificate.zhang17_arithmetic
#print axioms BSDPairCertificate.curve17_detector_of_descent
