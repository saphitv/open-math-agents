import OMAReductions.ParallelSerreMergedAdditivity
import FormalConjecturesForMathlib.RingTheory.IntersectionMultiplicity
import Mathlib

/-!
For a fixed finite-length module, the known additivity of intersection
multiplicity determines it on modules of finite projective dimension.

Build the dependency by copying the merged repository file
`proofs/SerreMultiplicityConjectures.intersectionMultiplicity_nonneg.R1.H2.lean`
(Git blob `10ff530204e1751cc5268c17fac8a4ed2d6b030c`) unchanged to
`OMAReductions/ParallelSerreMergedAdditivity.lean` in the pinned
formal-conjectures checkout. With the merged R1 reduction installed as
`OMAReductions/R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1.lean`,
run `lake build OMAReductions.ParallelSerreMergedAdditivity` from that checkout.
-/

namespace ParallelSerre

open CategoryTheory TensorProduct
open scoped BigOperators

variable {R : Type} [CommRing R]
variable {M : Type} [AddCommGroup M] [Module R M]

/-- The part of short-exact additivity needed after fixing the first argument. -/
def AdditiveInSecond (R : Type) [CommRing R] (M : Type)
    [AddCommGroup M] [Module R M] : Prop :=
  ∀ (A B C : Type) [AddCommGroup A] [Module R A] [Module.Finite R A]
    [AddCommGroup B] [Module R B] [Module.Finite R B]
    [AddCommGroup C] [Module R C] [Module.Finite R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C), Function.Injective f → Function.Exact f g →
      Function.Surjective g → IsFiniteLength R (B ⊗[R] M) →
      Module.intersectionMultiplicity R M B =
        Module.intersectionMultiplicity R M A + Module.intersectionMultiplicity R M C

private theorem tensor_length_free_pi (n : ℕ) :
    Module.length R (M ⊗[R] (Fin n → R)) = (n : ℕ∞) * Module.length R M := by
  rw [(TensorProduct.piScalarRight R R M (Fin n)).length_eq]
  simp

private theorem finiteLength_free_tensor (n : ℕ) (hf : IsFiniteLength R M) :
    IsFiniteLength R ((Fin n → R) ⊗[R] M) := by
  rw [← Module.length_ne_top_iff, (TensorProduct.comm R (Fin n → R) M).length_eq,
    tensor_length_free_pi]
  have hn : Module.length R M ≠ ⊤ := Module.length_ne_top_iff.mpr hf
  rw [← ENat.natCast_toNat hn, ← ENat.natCast_mul]
  exact ENat.natCast_ne_top _

variable [IsLocalRing R]

private theorem formula_of_projective (N : Type) [AddCommGroup N] [Module R N]
    [Module.Finite R N] [Module.Projective R N] :
    Module.intersectionMultiplicity R M N =
      (Module.finrank R N : ℤ) * (Module.length R M).toNat := by
  let : Module.Free R N := Module.free_of_flat_of_isLocalRing
  let e := (Module.finBasis R N).equivFun
  rw [Module.intersectionMultiplicity_of_projective,
    (TensorProduct.congr (LinearEquiv.refl R M) e).length_eq, tensor_length_free_pi]
  simp [ENat.toNat_mul]

variable [IsNoetherianRing R] [IsDomain R]

/-- The rank of a module with finite projective dimension gives its multiplicity
against a finite-length module, given short-exact additivity. -/
theorem formula (hadd : AdditiveInSecond R M) (hM : IsFiniteLength R M)
    (d : ℕ) (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N]
    (hd : HasProjectiveDimensionLE (ModuleCat.of R N) d) :
    Module.intersectionMultiplicity R M N =
      (Module.finrank R N : ℤ) * (Module.length R M).toNat := by
  induction d generalizing N with
  | zero =>
      let : Projective (ModuleCat.of R N) := projective_iff_hasProjectiveDimensionLT_one.mpr hd
      let : Module.Projective R N := (IsProjective.iff_projective N).mpr inferInstance
      exact formula_of_projective N
  | succ d ih =>
      obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' R N
      let K := LinearMap.ker g
      let f : K →ₗ[R] (Fin n → R) := K.subtype
      have hf : Function.Injective f := Subtype.val_injective
      have hex : Function.Exact f g := LinearMap.exact_subtype_ker_map g
      have hS := g.shortExact_shortComplexKer hg
      have hmid : HasProjectiveDimensionLE (ModuleCat.of R (Fin n → R)) d := by
        infer_instance
      have hpd : HasProjectiveDimensionLE (ModuleCat.of R K) d :=
        hS.hasProjectiveDimensionLT_X₁ (d + 1) hmid hd
      have hseq := hadd K (Fin n → R) N f g hf hex hg (finiteLength_free_tensor n hM)
      rw [formula_of_projective (Fin n → R), ih K hpd] at hseq
      have hn := K.finrank_quotient_add_finrank
      rw [(LinearMap.quotKerEquivOfSurjective g hg).finrank_eq] at hn
      rw [← hn, Nat.cast_add, add_mul] at hseq
      linarith

theorem nonneg (hadd : AdditiveInSecond R M) (hM : IsFiniteLength R M)
    (d : ℕ) (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N]
    (hd : HasProjectiveDimensionLE (ModuleCat.of R N) d) :
    0 ≤ Module.intersectionMultiplicity R M N := by
  rw [formula hadd hM d N hd]
  positivity

theorem vanish_of_rank_zero (hadd : AdditiveInSecond R M) (hM : IsFiniteLength R M)
    (d : ℕ) (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N]
    (hd : HasProjectiveDimensionLE (ModuleCat.of R N) d) (hr : Module.finrank R N = 0) :
    Module.intersectionMultiplicity R M N = 0 := by
  simp [formula hadd hM d N hd, hr]

#print axioms formula
#print axioms nonneg
#print axioms vanish_of_rank_zero

end ParallelSerre

namespace ParallelSerre

open CategoryTheory SerreTorSESAdditivity TensorProduct IsLocalRing

private theorem pd_le_of_finite_resolution {R : Type} [CommRing R] (d : ℕ)
    (N : Type) [AddCommGroup N] [Module R N] (hf : HasFiniteProjRes R d N) :
    HasProjectiveDimensionLE (ModuleCat.of R N) d := by
  induction d generalizing N with
  | zero =>
      obtain ⟨_, hp⟩ := hf
      exact projective_iff_hasProjectiveDimensionLT_one.mp
        ((IsProjective.iff_projective N).mp hp)
  | succ d ih =>
      obtain ⟨P, _, _, _, hP, f, hf, hK⟩ := hf
      have hshort := f.shortExact_shortComplexKer hf
      have hproj : Projective (ModuleCat.of R P) := (IsProjective.iff_projective P).mp hP
      exact (hshort.hasProjectiveDimensionLT_X₃_iff d hproj).mpr (ih (LinearMap.ker f) hK)

variable (R : Type) [CommRing R] [IsRegularLocalRing R]
  (M N : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]
  [AddCommGroup N] [Module R N] [Module.Finite R N]

/-- If the first factor has finite length, the other factor contributes only its rank. -/
theorem regular_local_formula (hM : IsFiniteLength R M) :
    Module.intersectionMultiplicity R M N =
      (Module.finrank R N : ℤ) * (Module.length R M).toNat := by
  let : IsDomain R := isDomain_of_isRegularLocalRing R
  have hadd : AdditiveInSecond R M := by
    intro A B C _ _ _ _ _ _ _ _ _ f g hf hex hg hlen
    exact (serre_h2_main R A B C M f g hf hex hg hlen).2
  let d := (maximalIdeal R).spanFinrank
  exact formula hadd hM d N (pd_le_of_finite_resolution d N
    (hasFiniteProjRes_of_isRegularLocalRing R N))

/-- The same formula with the finite-length module in the second slot. -/
theorem regular_local_formula_right (hM : IsFiniteLength R M) :
    Module.intersectionMultiplicity R N M =
      (Module.finrank R N : ℤ) * (Module.length R M).toNat := by
  rw [z72 N M, regular_local_formula R M N hM]

theorem regular_local_nonneg (hM : IsFiniteLength R M) :
    0 ≤ Module.intersectionMultiplicity R M N ∧ 0 ≤ Module.intersectionMultiplicity R N M := by
  rw [regular_local_formula R M N hM, regular_local_formula_right R M N hM]
  constructor <;> positivity

theorem regular_local_vanish_of_rank_zero (hM : IsFiniteLength R M) (hN : Module.finrank R N = 0) :
    Module.intersectionMultiplicity R M N = 0 ∧ Module.intersectionMultiplicity R N M = 0 := by
  simp [regular_local_formula R M N hM, regular_local_formula_right R M N hM, hN]

/-- A nonzero finite-length factor gives strict positivity exactly when the
other factor has positive rank. -/
theorem regular_local_pos_iff_rank_pos [Nontrivial M] (hM : IsFiniteLength R M) :
    0 < Module.intersectionMultiplicity R M N ↔ 0 < Module.finrank R N := by
  have hlen : 0 < (Module.length R M).toNat := by
    have hfinite := (Module.length_ne_top_iff (R := R) (M := M)).mpr hM
    have hpos : 0 < Module.length R M := Module.length_pos
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfinite
    rw [← hn] at hpos ⊢
    simpa using hpos
  rw [regular_local_formula R M N hM, mul_pos_iff_of_pos_right (by exact_mod_cast hlen)]
  exact_mod_cast (Iff.rfl : 0 < Module.finrank R N ↔ 0 < Module.finrank R N)

#print axioms regular_local_formula
#print axioms regular_local_formula_right
#print axioms regular_local_nonneg
#print axioms regular_local_vanish_of_rank_zero
#print axioms regular_local_pos_iff_rank_pos

end ParallelSerre
