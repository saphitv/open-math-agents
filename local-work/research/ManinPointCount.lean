import OMAStatements.S_mo_468145

namespace ManinPointCount

open OMA.S_mo_468145

abbrev Block (n : ℕ) (K : Type*) := Matrix (Fin n) (Fin n) K

variable {n : ℕ} {K : Type*} [Field K]

def commutator (a : Block n K) : Block n K →ₗ[K] Block n K :=
  LinearMap.mulLeft K a - LinearMap.mulRight K a

def relationsMap (ab : Block n K × Block n K) :
    (Block n K × Block n K) →ₗ[K] (Block n K × Block n K) × Block n K :=
  let c := LinearMap.fst K (Block n K) (Block n K)
  let d := LinearMap.snd K (Block n K) (Block n K)
  (((commutator ab.1).comp c).prod ((commutator ab.2).comp d)).prod
    ((commutator ab.1).comp d + (commutator ab.2).comp c)

theorem mem_ker_iff (a b c d : Block n K) :
    (c, d) ∈ (relationsMap (a, b)).ker ↔ ManinRelations ![a, b, c, d] := by
  change ((a * c - c * a, b * d - d * b), a * d - d * a + (b * c - c * b)) = 0 ↔
    a * c = c * a ∧ b * d = d * b ∧ a * d - d * a = c * b - b * c
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, sub_eq_zero, and_assoc]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨h₁, h₂, by rw [(add_eq_zero_iff_eq_neg).mp h₃, neg_sub]⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨h₁, h₂, ?_⟩
    rw [h₃]
    abel

def solutionEquiv :
    {M : Fin 4 → Block n K // ManinRelations M} ≃
      Σ ab : Block n K × Block n K, (relationsMap ab).ker where
  toFun M :=
    ⟨(M.val 0, M.val 1), ⟨(M.val 2, M.val 3),
      (mem_ker_iff _ _ _ _).mpr (by simpa [ManinRelations] using M.prop)⟩⟩
  invFun S :=
    ⟨![S.1.1, S.1.2, S.2.val.1, S.2.val.2],
      (mem_ker_iff _ _ _ _).mp S.2.prop⟩
  left_inv M := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  right_inv := by
    rintro ⟨⟨a, b⟩, ⟨⟨c, d⟩, h⟩⟩
    rfl

theorem count_eq_sum [Fintype K] :
    Nat.card {M : Fin 4 → Block n K // ManinRelations M} =
      ∑ ab : Block n K × Block n K,
        Fintype.card K ^ Module.finrank K (relationsMap ab).ker := by
  classical
  rw [Nat.card_congr solutionEquiv, Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro ab _
  let _ : Fintype (relationsMap ab).ker := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K)]

end ManinPointCount

#print axioms ManinPointCount.count_eq_sum
