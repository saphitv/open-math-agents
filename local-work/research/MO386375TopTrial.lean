import OMAStatements.S_mo_386375

open MeasureTheory Set
open scoped BigOperators ENNReal
namespace MO386375Finite
open OMA.S_mo_386375
abbrev Cell := ℝ × ℝ
def reg (s : Finset Cell) : Set ℝ := ⋃ p ∈ s, Ioo p.1 p.2
def Good (c : Finset Cell) : Prop :=
  (∀ p ∈ c, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1) ∧
  (∀ p ∈ c, ∀ q ∈ c, p ≠ q → Disjoint (Ioo p.1 p.2) (Ioo q.1 q.2))
def Fits (c : Finset Cell) (A : Set ℝ) : Prop :=
  ∃ s : Finset Cell, s ⊆ c ∧ A =ᵐ[volume] reg s
noncomputable def rate : ℝ := 1 / 100000
axiom exists_grid (F : Finset (Set ℝ)) (hF : ∀ A ∈ F, IsU A) : ∃ c, Good c ∧ ∀ A ∈ F, Fits c A
axiom realize_profile {c : Finset Cell} (hc : Good c) {A B : Set ℝ} (hA : Fits c A) (hB : Fits c B) (hpos : 0 < volume.real A) : ∃ W, IsU W ∧ ∀ O, Fits c O → volume.real (W ∩ O) = rate * (volume.real (A ∩ O) + volume.real (B ∩ O))
private abbrev cake : Set ℝ := Icc 0 1

private theorem cake_admissible : IsU cake := by
  refine ⟨{(0,1)}, by simp, ?_, ?_, ?_⟩ <;> simp [cake]

private theorem within_cake {A : Set ℝ} (hA : IsU A) : A ⊆ cake := by
  obtain ⟨s, _, _, hbounds, rfl⟩ := hA
  rintro x hx
  obtain ⟨p, hp, hx⟩ : ∃ p ∈ s, x ∈ Icc p.1 p.2 := by simpa only [mem_iUnion] using hx
  exact ⟨(hbounds p hp).1.trans hx.1, hx.2.trans (hbounds p hp).2⟩

private theorem finite_on_cake {A : Set ℝ} (h : A ⊆ cake) : volume A ≠ ∞ :=
  ne_top_of_le_ne_top (by simp [cake, Real.volume_Icc]) (measure_mono h)

private theorem admissible_positive {A : Set ℝ} (hA : IsU A) : 0 < volume.real A := by
  have hfin := finite_on_cake (within_cake hA)
  obtain ⟨s, hs, hlt, _, hS⟩ := hA
  obtain ⟨p, hp⟩ := hs
  have hsub : Icc p.1 p.2 ⊆ A := by
    rw [hS]
    exact subset_iUnion₂_of_subset p hp Subset.rfl
  have hmono := measureReal_mono (μ := volume) hsub hfin
  rw [Real.volume_real_Icc_of_le (hlt p hp).le] at hmono
  linarith [hlt p hp]

private def allowed (F : Finset (Set ℝ)) (A B : Set ℝ) : Set (Set ℝ) :=
  {W | IsU W ∧ ∀ O, O = A ∨ O = B ∨ O = cake ∨ O ∈ F →
    volume.real (W ∩ O) = rate * (volume.real (A ∩ O) + volume.real (B ∩ O))}

private theorem allowed_comm (F : Finset (Set ℝ)) (A B : Set ℝ) :
    allowed F A B = allowed F B A := by
  ext W
  simp only [allowed, mem_ofPred_eq]
  constructor <;> rintro ⟨hW, h⟩ <;> refine ⟨hW, fun O hO => ?_⟩ <;>
    rw [add_comm] <;> apply h <;> tauto

private theorem allowed_exists (F : Finset (Set ℝ)) (hF : ∀ O ∈ F, IsU O)
    {A B : Set ℝ} (hA : IsU A) (hB : IsU B) : (allowed F A B).Nonempty := by
  classical
  let S := insert A (insert B (insert cake F))
  have hS : ∀ O ∈ S, IsU O := by
    intro O hO
    simp only [S, Finset.mem_insert] at hO
    rcases hO with rfl | rfl | rfl | h
    · exact hA
    · exact hB
    · exact cake_admissible
    · exact hF _ h
  obtain ⟨c, hc, hfits⟩ := exists_grid S hS
  obtain ⟨W, hW, hv⟩ := realize_profile hc (hfits A (by simp [S]))
    (hfits B (by simp [S])) (admissible_positive hA)
  exact ⟨W, hW, fun O hO => hv O (hfits O (by simpa [S] using hO))⟩

private noncomputable def pickAllocation (s : Set (Set ℝ)) : Set ℝ := by
  classical
  exact if h : s.Nonempty then h.choose else ∅

private theorem pick_mem {s : Set (Set ℝ)} (h : s.Nonempty) : pickAllocation s ∈ s := by
  classical
  simpa [pickAllocation, h] using h.choose_spec

/-- For any fixed finite list of true preferences, one symmetric deterministic rule
uses admissible interval unions, stays under the budget, and gives every admissible
type positive utility. Every type on the list is truthful against arbitrary reports. -/
theorem finite_truthful (F : Finset (Set ℝ)) (hF : ∀ O ∈ F, IsU O) :
    ∃ f : Set ℝ → Set ℝ → Set ℝ,
      (∀ A B, IsU A → IsU B → IsU (f A B)) ∧
      (∀ A B, f A B = f B A) ∧
      (∀ A B, IsU A → IsU B → volume (f A B) < ENNReal.ofReal (1 / 10000)) ∧
      (∀ A B, IsU A → IsU B → 0 < volume (f A B ∩ A)) ∧
      (∀ A ∈ F, ∀ B, IsU B → ∀ X, IsU X →
        volume (f X B ∩ A) ≤ volume (f A B ∩ A)) := by
  classical
  let f := fun A B => pickAllocation (allowed F A B)
  have spec (A B : Set ℝ) (hA : IsU A) (hB : IsU B) : f A B ∈ allowed F A B :=
    pick_mem (allowed_exists F hF hA hB)
  refine ⟨f, fun A B hA hB => (spec A B hA hB).1,
    fun A B => congrArg pickAllocation (allowed_comm F A B), ?_, ?_, ?_⟩
  · intro A B hA hB
    have hh := spec A B hA hB
    have h := hh.2 cake (Or.inr (Or.inr (Or.inl rfl)))
    rw [inter_eq_left.mpr (within_cake hh.1), inter_eq_left.mpr (within_cake hA),
      inter_eq_left.mpr (within_cake hB)] at h
    have hsize (S : Set ℝ) (hS : IsU S) : volume.real S ≤ 1 := by
      have := measureReal_mono (μ := volume) (within_cake hS) (finite_on_cake Subset.rfl)
      simpa [cake, Real.volume_real_Icc] using this
    apply (ENNReal.toReal_lt_toReal (finite_on_cake (within_cake hh.1)) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (by norm_num)]
    change volume.real (f A B) < _
    rw [h, rate]
    linarith [hsize A hA, hsize B hB]
  · intro A B hA hB
    have h := (spec A B hA hB).2 A (Or.inl rfl)
    rw [inter_self] at h
    have hp : 0 < volume.real (f A B ∩ A) := by
      rw [h, rate]
      positivity [admissible_positive hA, measureReal_nonneg (μ := volume) (s := B ∩ A)]
    exact pos_iff_ne_zero.mpr (fun hz => by simp [measureReal_def, hz] at hp)
  · intro A hAF B hB X hX
    have hA := hF A hAF
    have hleft := (spec X B hX hB).2 A (Or.inr (Or.inr (Or.inr hAF)))
    have hright := (spec A B hA hB).2 A (Or.inl rfl)
    have hmono := measureReal_mono (μ := volume) (inter_subset_right (s := X) (t := A))
      (finite_on_cake (within_cake hA))
    rw [inter_self] at hright
    have fin (S : Set ℝ) : volume (S ∩ A) ≠ ∞ :=
      finite_on_cake (inter_subset_right.trans (within_cake hA))
    apply (ENNReal.toReal_le_toReal (fin _) (fin _)).mp
    change volume.real _ ≤ volume.real _
    rw [hleft, hright]
    exact mul_le_mul_of_nonneg_left (add_le_add_left hmono _) (by norm_num [rate])

/-- At a full-cake profile, an actual admissible allocation has density one on
some rational closed test interval. A constant interior density cannot match all
rational-interval utilities simultaneously. -/
theorem rational_test_obstruction {W : Set ℝ} (hW : IsU W) {d : ℝ} (hd : d < 1) :
    ∃ a b : ℚ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      d * volume.real (Icc (a : ℝ) (b : ℝ)) < volume.real (W ∩ Icc (a : ℝ) (b : ℝ)) := by
  obtain ⟨s, hs, hlt, hbox, hW⟩ := hW
  obtain ⟨p, hp⟩ := hs
  obtain ⟨a, hpa, har⟩ := exists_rat_btwn (hlt p hp)
  obtain ⟨b, hab, hbr⟩ := exists_rat_btwn har
  have ha : (0 : ℝ) ≤ a := ((hbox p hp).1.trans hpa.le)
  have hb : (b : ℝ) ≤ 1 := hbr.le.trans (hbox p hp).2
  refine ⟨a, b, by exact_mod_cast ha, by exact_mod_cast hab, by exact_mod_cast hb, ?_⟩
  have hsub : Icc (a : ℝ) (b : ℝ) ⊆ W := by
    rw [hW]
    exact subset_iUnion₂_of_subset p hp (Icc_subset_Icc hpa.le hbr.le)
  rw [inter_eq_right.mpr hsub, Real.volume_real_Icc_of_le hab.le]
  exact mul_lt_of_lt_one_left (sub_pos.mpr hab) hd

end MO386375Finite
