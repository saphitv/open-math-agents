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

axiom slice_grid (c : Finset Cell) (hc : Good c) (w : Cell → ℝ)
    (hw : ∀ p ∈ c, 0 ≤ w p ∧ w p ≤ 1) (hpos : ∃ p ∈ c, 0 < w p) :
    ∃ W, IsU W ∧ ∀ t : Finset Cell, t ⊆ c →
      volume.real (W ∩ reg t) = ∑ p ∈ t, w p * (p.2-p.1)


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
end MO386375Finite
