import FormalConjecturesForMathlib.RingTheory.IntersectionMultiplicity
import Mathlib

/-!
For a fixed finite-length module, the known additivity of intersection
multiplicity determines it on modules of finite projective dimension.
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

variable [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]

private theorem formula_of_projective (N : Type) [AddCommGroup N] [Module R N]
    [Module.Finite R N] [Module.Projective R N] :
    Module.intersectionMultiplicity R M N =
      (Module.finrank R N : ℤ) * (Module.length R M).toNat := by
  let : Module.Free R N := Module.free_of_flat_of_isLocalRing
  let e := (Module.finBasis R N).equivFun
  rw [Module.intersectionMultiplicity_of_projective,
    (TensorProduct.congr (LinearEquiv.refl R M) e).length_eq, tensor_length_free_pi]
  simp [ENat.toNat_mul]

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
