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
