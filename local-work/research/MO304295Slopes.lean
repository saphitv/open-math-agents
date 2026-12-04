import Mathlib

namespace APPacking
open Finset

def ap (a d t : ℕ) : Finset ℕ := (range t).image (fun j => a + j*d)

def choices (t m a : ℕ) (F : Finset ℕ) : Finset ℕ :=
  (Ico m (2*m)).filter fun d => Disjoint (ap a d t) F

theorem mem_choices {t m a d : ℕ} {F : Finset ℕ} :
    d ∈ choices t m a F ↔ d ∈ Ico m (2*m) ∧ Disjoint (ap a d t) F :=
  mem_filter

theorem many_choices {t m a : ℕ} {F : Finset ℕ} (ha : a ∉ F) :
    m - t*F.card ≤ (choices t m a F).card := by
  let bad := (Ico m (2*m)).filter fun d => ¬Disjoint (ap a d t) F
  let slope (p : ℕ × ℕ) := (p.2 - a) / p.1
  have hcover : bad ⊆ ((range t) ×ˢ F).image slope := by
    intro d hd
    obtain ⟨x, hx, hxF⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp hd).2
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    have hjpos : 0 < j := by
      by_contra! h
      have hj0 : j = 0 := by omega
      exact ha (by simpa [hj0] using hxF)
    exact mem_image.mpr ⟨(j, a+j*d), mk_mem_product hj hxF, by
      simp [slope, Nat.mul_div_cancel_left d hjpos]⟩
  have hbad : bad.card ≤ t*F.card := calc
    bad.card ≤ (((range t) ×ˢ F).image slope).card := card_le_card hcover
    _ ≤ ((range t) ×ˢ F).card := card_image_le
    _ = t*F.card := by simp
  have hsum : (choices t m a F).card + bad.card = (Ico m (2*m)).card :=
    card_filter_add_card_filter_not _
  rw [Nat.card_Ico] at hsum
  omega

end APPacking
