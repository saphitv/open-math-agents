import Mathlib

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
