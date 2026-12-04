import OMAStatements.S_mo_386375

/-!
# Finite truthfulness tests for public cake sharing

An admissible report is a finite union of nondegenerate closed intervals in
the unit interval. For a given finite family of protected true preferences,
cut at the endpoints of those preferences and the two current reports. Select
a prefix in each cell of relative length 0, 1/100000, or 2/100000 according
to how many reports contain it. Matching utilities on the finite grid makes
truthful reporting optimal for every protected type against every deviation.
-/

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


private noncomputable def endpointCells (E : Finset ℝ) : Finset Cell :=
  (E ×ˢ E).filter fun p =>
    0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 ∧ ∀ y ∈ E, ¬ (p.1 < y ∧ y < p.2)

private lemma mem_endpointCells {E : Finset ℝ} {p : Cell} :
    p ∈ endpointCells E ↔ (p.1 ∈ E ∧ p.2 ∈ E) ∧
      0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 ∧ ∀ y ∈ E, ¬ (p.1 < y ∧ y < p.2) := by
  classical
  simp [endpointCells]

private lemma endpointCells_good (E : Finset ℝ) : Good (endpointCells E) := by
  constructor
  · intro p hp
    obtain ⟨_, h0, hlt, h1, _⟩ := mem_endpointCells.mp hp
    exact ⟨h0, hlt, h1⟩
  · intro p hp q hq hpq
    obtain ⟨⟨hpL, hpR⟩, _, _, _, hpGap⟩ := mem_endpointCells.mp hp
    obtain ⟨⟨hqL, hqR⟩, _, _, _, hqGap⟩ := mem_endpointCells.mp hq
    refine Set.disjoint_left.mpr fun x hx hy => hpq (Prod.ext ?_ ?_)
    · apply le_antisymm
      · exact le_of_not_gt fun h => hqGap _ hpL ⟨h, hx.1.trans hy.2⟩
      · exact le_of_not_gt fun h => hpGap _ hqL ⟨h, hy.1.trans hx.2⟩
    · apply le_antisymm
      · exact le_of_not_gt fun h => hpGap _ hqR ⟨hx.1.trans hy.2, h⟩
      · exact le_of_not_gt fun h => hqGap _ hpR ⟨hy.1.trans hx.2, h⟩

private lemma cover_by_endpointCell (E : Finset ℝ) {a b x : ℝ}
    (ha : a ∈ E) (hb : b ∈ E) (h0 : 0 ≤ a) (h1 : b ≤ 1)
    (hx : x ∈ Icc a b) (hxE : x ∉ E) :
    ∃ p ∈ endpointCells E, x ∈ Ioo p.1 p.2 ∧ Ioo p.1 p.2 ⊆ Icc a b := by
  classical
  let L := E.filter fun y => y < x
  let R := E.filter fun y => x < y
  have haL : a ∈ L := Finset.mem_filter.mpr ⟨ha, lt_of_le_of_ne hx.1 (fun e => hxE (e ▸ ha))⟩
  have hbR : b ∈ R := Finset.mem_filter.mpr ⟨hb, lt_of_le_of_ne hx.2 (fun e => hxE (e ▸ hb))⟩
  let l := L.max' ⟨a, haL⟩
  let r := R.min' ⟨b, hbR⟩
  have hl : l ∈ L := L.max'_mem _
  have hr : r ∈ R := R.min'_mem _
  obtain ⟨hlE, hlx⟩ := Finset.mem_filter.mp hl
  obtain ⟨hrE, hxr⟩ := Finset.mem_filter.mp hr
  have hal : a ≤ l := L.le_max' _ haL
  have hrb : r ≤ b := R.min'_le _ hbR
  refine ⟨(l, r), mem_endpointCells.mpr ⟨⟨hlE, hrE⟩, h0.trans hal, hlx.trans hxr, hrb.trans h1, ?_⟩,
    ⟨hlx, hxr⟩, fun y hy => ⟨hal.trans hy.1.le, hy.2.le.trans hrb⟩⟩
  intro y hy hinside
  rcases lt_trichotomy y x with hyx | heq | hxy
  · exact (not_lt_of_ge (L.le_max' y (Finset.mem_filter.mpr ⟨hy, hyx⟩))) hinside.1
  · exact hxE (heq ▸ hy)
  · exact (not_lt_of_ge (R.min'_le y (Finset.mem_filter.mpr ⟨hy, hxy⟩))) hinside.2

theorem exists_grid (F : Finset (Set ℝ)) (hF : ∀ A ∈ F, IsU A) :
    ∃ c, Good c ∧ ∀ A ∈ F, Fits c A := by
  classical
  let parts (A : Set ℝ) : Finset Cell := if h : IsU A then h.choose else ∅
  let allParts := F.biUnion parts
  let E := allParts.image Prod.fst ∪ allParts.image Prod.snd
  refine ⟨endpointCells E, endpointCells_good E, ?_⟩
  intro A hA
  have hU := hF A hA
  have spec : (∀ p ∈ parts A, 0 ≤ p.1 ∧ p.2 ≤ 1) ∧
      A = ⋃ p ∈ parts A, Icc p.1 p.2 := by
    simpa [parts, hU] using hU.choose_spec.2.2
  let s := (endpointCells E).filter fun p => Ioo p.1 p.2 ⊆ A
  refine ⟨s, Finset.filter_subset _ _, ?_⟩
  filter_upwards [E.finite_toSet.countable.ae_notMem volume] with x hx
  apply propext
  constructor
  · intro hxA
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (spec.2 ▸ hxA)
    have hpall : p ∈ allParts := Finset.mem_biUnion.mpr ⟨A, hA, hp⟩
    have hpL : p.1 ∈ E := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hpall)
    have hpR : p.2 ∈ E := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hpall)
    obtain ⟨q, hq, hxq, hsub⟩ := cover_by_endpointCell E hpL hpR
      (spec.1 p hp).1 (spec.1 p hp).2 hxp hx
    have hs : q ∈ s := Finset.mem_filter.mpr ⟨hq, fun y hy => by
      rw [spec.2]
      exact mem_iUnion₂_of_mem hp (hsub hy)⟩
    exact mem_iUnion₂_of_mem hs hxq
  · intro hxs
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hxs
    exact (Finset.mem_filter.mp hq).2 hxq


lemma slice_grid (c : Finset Cell) (hc : Good c) (w : Cell → ℝ)
    (hw : ∀ p ∈ c, 0 ≤ w p ∧ w p ≤ 1) (hpos : ∃ p ∈ c, 0 < w p) :
    ∃ W, IsU W ∧ ∀ t : Finset Cell, t ⊆ c →
      volume.real (W ∩ reg t) = ∑ p ∈ t, w p * (p.2 - p.1) := by
  classical
  let cut (p : Cell) := p.1 + w p * (p.2 - p.1)
  let pos := c.filter fun p => 0 < w p
  let pieces := pos.image fun p => (p.1, cut p)
  let W := ⋃ p ∈ pos, Icc p.1 (cut p)
  have cut_le {p : Cell} (hp : p ∈ c) : cut p ≤ p.2 := by
    have h := mul_le_mul_of_nonneg_right (hw p hp).2 (sub_nonneg.mpr (hc.1 p hp).2.1.le)
    dsimp [cut]
    linarith
  have cut_lt {p : Cell} (hp : p ∈ pos) : p.1 < cut p := by
    obtain ⟨hpc, hwp⟩ := Finset.mem_filter.mp hp
    exact lt_add_of_pos_right _ (mul_pos hwp (sub_pos.mpr (hc.1 p hpc).2.1))
  have sub {p : Cell} (hp : p ∈ c) : Ioo p.1 (cut p) ⊆ Ioo p.1 p.2 :=
    fun _ hx => ⟨hx.1, hx.2.trans_le (cut_le hp)⟩
  refine ⟨W, ⟨pieces, ?_, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨p, hp, hwp⟩ := hpos
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hwp⟩)⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact cut_lt hp
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hpc := (Finset.mem_filter.mp hp).1
    exact ⟨(hc.1 p hpc).1, (cut_le hpc).trans (hc.1 p hpc).2.2⟩
  · ext x
    simp [W, pieces]
  · intro t ht
    have hopen : W =ᵐ[volume] ⋃ p ∈ pos, Ioo p.1 (cut p) :=
      ae_eq_set_biUnion pos.finite_toSet.countable (fun _ _ => Ioo_ae_eq_Icc.symm)
    have hinter : (⋃ p ∈ pos, Ioo p.1 (cut p)) ∩ reg t = ⋃ q ∈ t, Ioo q.1 (cut q) := by
      ext x
      simp only [reg, mem_inter_iff, mem_iUnion]
      constructor
      · rintro ⟨⟨p, hp, hx⟩, q, hq, hxq⟩
        have hpc := (Finset.mem_filter.mp hp).1
        have heq : p = q := by
          by_contra hn
          exact Set.disjoint_left.mp (hc.2 p hpc q (ht hq) hn) (sub hpc hx) hxq
        exact ⟨p, heq ▸ hq, hx⟩
      · rintro ⟨q, hq, hx⟩
        have hqc := ht hq
        have hposq : 0 < w q := by
          apply lt_of_le_of_ne (hw q hqc).1
          intro hz
          have hl := hx.1.trans hx.2
          simp [cut, ← hz] at hl
        exact ⟨⟨q, Finset.mem_filter.mpr ⟨hqc, hposq⟩, hx⟩, q, hq, sub hqc hx⟩
    calc
      volume.real (W ∩ reg t) = volume.real ((⋃ p ∈ pos, Ioo p.1 (cut p)) ∩ reg t) :=
        measureReal_congr (ae_eq_set_inter hopen (ae_eq_refl _))
      _ = volume.real (⋃ q ∈ t, Ioo q.1 (cut q)) := by rw [hinter]
      _ = ∑ q ∈ t, volume.real (Ioo q.1 (cut q)) := by
        apply measureReal_biUnion_finset
        · intro p hp q hq hpq
          exact (hc.2 p (ht hp) q (ht hq) hpq).mono (sub (ht hp)) (sub (ht hq))
        · exact fun _ _ => measurableSet_Ioo
        · intro q _
          simp [Real.volume_Ioo]
      _ = ∑ q ∈ t, w q * (q.2 - q.1) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have hlen := mul_nonneg (hw q (ht hq)).1 (sub_nonneg.mpr (hc.1 q (ht hq)).2.1.le)
        rw [Real.volume_real_Ioo_of_le (show q.1 ≤ cut q from le_add_of_nonneg_right hlen)]
        simp [cut]


private theorem payoff_reg_inter {c s t : Finset Cell} (hc : Good c)
    (hs : s ⊆ c) (ht : t ⊆ c) : reg s ∩ reg t = reg (t ∩ s) := by
  classical
  ext x
  simp only [reg, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_inter]
  constructor
  · rintro ⟨⟨p, hp, hxp⟩, q, hq, hxq⟩
    have h : p = q := by
      by_contra hn
      exact Set.disjoint_left.mp (hc.2 p (hs hp) q (ht hq) hn) hxp hxq
    subst q
    exact ⟨p, ⟨hq, hp⟩, hxp⟩
  · rintro ⟨p, ⟨htp, hsp⟩, hx⟩
    exact ⟨⟨p, hsp, hx⟩, p, htp, hx⟩

private theorem payoff_reg_volume {c s : Finset Cell} (hc : Good c) (hs : s ⊆ c) :
    volume.real (reg s) = ∑ p ∈ s, (p.2 - p.1) := by
  classical
  have hd : (s : Set Cell).PairwiseDisjoint (fun p => Ioo p.1 p.2) :=
    fun p hp q hq hne => hc.2 p (hs hp) q (hs hq) hne
  rw [reg, measureReal_biUnion_finset hd (fun _ _ => measurableSet_Ioo)
    (fun _ _ => by simp [Real.volume_Ioo])]
  exact Finset.sum_congr rfl fun p hp =>
    Real.volume_real_Ioo_of_le (hc.1 p (hs hp)).2.1.le

private theorem payoff_inter_volume {c s t : Finset Cell} (hc : Good c)
    (hs : s ⊆ c) (ht : t ⊆ c) {A O : Set ℝ}
    (hA : A =ᵐ[volume] reg s) (hO : O =ᵐ[volume] reg t) :
    volume.real (A ∩ O) = ∑ p ∈ t, (if p ∈ s then (p.2 - p.1) else 0) := by
  classical
  rw [measureReal_congr (ae_eq_set_inter hA hO), payoff_reg_inter hc hs ht,
    payoff_reg_volume hc (Finset.inter_subset_left.trans ht), ← Finset.filter_mem_eq_inter,
    Finset.sum_filter]

theorem realize_profile {c : Finset Cell} (hc : Good c) {A B : Set ℝ}
    (hA : Fits c A) (hB : Fits c B) (hpos : 0 < volume.real A) :
    ∃ W, IsU W ∧ ∀ O, Fits c O →
      volume.real (W ∩ O) = rate * (volume.real (A ∩ O) + volume.real (B ∩ O)) := by
  classical
  obtain ⟨s, hs, hAs⟩ := hA
  obtain ⟨u, hu, hBu⟩ := hB
  let w : Cell → ℝ := fun p =>
    rate * ((if p ∈ s then 1 else 0) + (if p ∈ u then 1 else 0))
  have hw : ∀ p ∈ c, 0 ≤ w p ∧ w p ≤ 1 := by
    intro p _
    by_cases hps : p ∈ s <;> by_cases hpu : p ∈ u <;> norm_num [w, hps, hpu, rate]
  have hsne : s.Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    rw [measureReal_congr hAs, payoff_reg_volume hc hs, he] at hpos
    simp at hpos
  obtain ⟨p, hps⟩ := hsne
  have hpw : 0 < w p := by
    by_cases hpu : p ∈ u <;> norm_num [w, hps, hpu, rate]
  obtain ⟨W, hW, hslice⟩ := slice_grid c hc w hw ⟨p, hs hps, hpw⟩
  refine ⟨W, hW, ?_⟩
  rintro O ⟨t, ht, hOt⟩
  rw [measureReal_congr (ae_eq_set_inter (ae_eq_refl W) hOt), hslice t ht,
    payoff_inter_volume hc hs ht hAs hOt, payoff_inter_volume hc hu ht hBu hOt,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hqs : q ∈ s <;> by_cases hqu : q ∈ u <;> simp [w, hqs, hqu]
  all_goals ring

private abbrev cake : Set ℝ := Icc 0 1

private theorem cake_admissible : IsU cake := by
  refine ⟨{(0,1)}, by simp, ?_, ?_, ?_⟩ <;> simp [cake]

private theorem within_cake {A : Set ℝ} (hA : IsU A) : A ⊆ cake := by
  obtain ⟨s, _, _, hbounds, rfl⟩ := hA
  rintro x hx
  obtain ⟨p, hp, hx⟩ := mem_iUnion₂.mp hx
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
        volume (f X B ∩ A) ≤ volume (f A B ∩ A)) ∧
      (∀ A B X, IsU A → IsU B → IsU X → ∀ T ∈ F, T ⊆ A →
        volume.real (f X B ∩ A) ≤ volume.real (f A B ∩ A) + volume.real (A \ T)) := by
  classical
  let f := fun A B => pickAllocation (allowed F A B)
  have spec (A B : Set ℝ) (hA : IsU A) (hB : IsU B) : f A B ∈ allowed F A B :=
    pick_mem (allowed_exists F hF hA hB)
  refine ⟨f, fun A B hA hB => (spec A B hA hB).1,
    fun A B => congrArg pickAllocation (allowed_comm F A B), ?_, ?_, ?_, ?_⟩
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

  · intro A B X hA hB hX T hT hTA
    have hcA := within_cake hA
    have hcomp : f X B ∩ A ⊆ (f X B ∩ T) ∪ (A \ T) := by
      intro x hx
      by_cases hxT : x ∈ T
      · exact Or.inl ⟨hx.1, hxT⟩
      · exact Or.inr ⟨hx.2, hxT⟩
    have hbounded : (f X B ∩ T) ∪ (A \ T) ⊆ cake :=
      union_subset (inter_subset_right.trans (hTA.trans hcA)) (sdiff_subset.trans hcA)
    have htruth := (spec A B hA hB).2 A (Or.inl rfl)
    have hreport := (spec X B hX hB).2 T (Or.inr (Or.inr (Or.inr hT)))
    rw [inter_self] at htruth
    have h1 : volume.real (X ∩ T) ≤ volume.real A :=
      measureReal_mono (inter_subset_right.trans hTA) (finite_on_cake hcA)
    have h2 : volume.real (B ∩ T) ≤ volume.real (B ∩ A) :=
      measureReal_mono (inter_subset_inter_right B hTA) (finite_on_cake (inter_subset_right.trans hcA))
    calc
      _ ≤ volume.real ((f X B ∩ T) ∪ (A \ T)) := measureReal_mono hcomp (finite_on_cake hbounded)
      _ ≤ volume.real (f X B ∩ T) + volume.real (A \ T) := measureReal_union_le _ _
      _ ≤ _ := by
        rw [htruth, hreport]
        exact add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num [rate])) _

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

#print axioms exists_grid
#print axioms slice_grid
#print axioms realize_profile
#print axioms finite_truthful
#print axioms rational_test_obstruction

end MO386375Finite
