import Mathlib
import FormalConjecturesForMathlib.Combinatorics.LatinSquare

namespace LatinGreedy
open Finset Function

def Partial {n k : ℕ} (L : LatinSquare n) (R C : Fin k → Fin n) : Prop :=
  Injective R ∧ Injective C ∧ Injective (fun i => L.mat (R i) (C i))

lemma extend {n k : ℕ} {L : LatinSquare n} {R C : Fin k → Fin n}
    (h : Partial L R C) {r c : Fin n} (hr : r ∉ Set.range R)
    (hc : c ∉ Set.range C) (hs : L.mat r c ∉ Set.range (fun i => L.mat (R i) (C i))) :
    Partial L (Fin.cons r R) (Fin.cons c C) := by
  refine ⟨Fin.cons_injective_iff.mpr ⟨hr, h.1⟩, Fin.cons_injective_iff.mpr ⟨hc,h.2.1⟩, ?_⟩
  have he : (fun i : Fin (k+1) => L.mat ((Fin.cons r R : Fin (k+1) → Fin n) i) ((Fin.cons c C : Fin (k+1) → Fin n) i)) =
      Fin.cons (L.mat r c) (fun i => L.mat (R i) (C i)) := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [he]
  exact Fin.cons_injective_iff.mpr ⟨hs,h.2.2⟩

lemma extend_in_row {n k : ℕ} {L : LatinSquare n} {R C : Fin k → Fin n}
    (h : Partial L R C) (hsize : 2*k < n) {r : Fin n} (hr : r ∉ Set.range R) :
    ∃ c : Fin n, Partial L (Fin.cons r R) (Fin.cons c C) := by
  classical
  let e := Equiv.ofBijective (L.mat r) (L.row_injective r).bijective_of_finite
  let used := univ.image C
  let blocked := univ.image (fun i => e.symm (L.mat (R i) (C i)))
  have hu : used.card ≤ k := by simpa [used] using (card_image_le (s := univ) (f := C))
  have hb : blocked.card ≤ k := by
    simpa [blocked] using (card_image_le (s := univ) (f := fun i => e.symm (L.mat (R i) (C i))))
  have hcard := card_union_le used blocked
  have ht : (used ∪ blocked).card < (univ : Finset (Fin n)).card := by
    simp only [card_univ,Fintype.card_fin]; omega
  obtain ⟨c, _, hfree⟩ := exists_mem_notMem_of_card_lt_card ht
  refine ⟨c, extend h hr ?_ ?_⟩
  · rintro ⟨i,rfl⟩
    exact hfree (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
  · rintro ⟨i, he⟩
    apply hfree
    apply mem_union_right
    apply mem_image.mpr
    exact ⟨i, mem_univ _, (congrArg e.symm he).trans (e.symm_apply_apply c)⟩

lemma half_bound (n k : ℕ) (L : LatinSquare n) (hk : 2*k ≤ n+1) :
    ∃ R C : Fin k → Fin n, Partial L R C := by
  induction k with
  | zero => exact ⟨Fin.elim0, Fin.elim0, by exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
  | succ k ih =>
    obtain ⟨R,C,h⟩ := ih (by omega)
    have hn : ¬ Surjective R := by
      intro sur
      have := Fintype.card_le_of_surjective R sur
      simp only [Fintype.card_fin] at this
      omega
    obtain ⟨r,hr⟩ : ∃ r, r ∉ Set.range R := by simpa [Surjective] using hn
    obtain ⟨c,hc⟩ := extend_in_row h (by omega) hr
    exact ⟨Fin.cons r R, Fin.cons c C, hc⟩

/-- Replace a selected cell by the two opposite cells in a rectangle.
Both new symbols must be fresh and different. -/
lemma rectangle_exchange {n k : ℕ} {L : LatinSquare n} {R C : Fin k → Fin n}
    (h : Partial L R C) (i : Fin k) (r c : Fin n) (hr : r ∉ Set.range R)
    (hc : c ∉ Set.range C)
    (hx : L.mat (R i) c ∉ Set.range (fun j => L.mat (R j) (C j)))
    (hy : L.mat r (C i) ∉ Set.range (fun j => L.mat (R j) (C j)))
    (hne : L.mat (R i) c ≠ L.mat r (C i)) :
    Partial L (Fin.cons r R) (Fin.cons (C i) (Function.update C i c)) := by
  classical
  let U := Function.update C i c
  have hU (j : Fin k) (hj : j ≠ i) : U j = C j := Function.update_of_ne hj ..
  have hi : U i = c := Function.update_self ..
  have rep : Partial L R U := by
    refine ⟨h.1, ?_, ?_⟩
    · intro j l he
      by_cases hj : j = i <;> by_cases hl : l = i
      · exact hj.trans hl.symm
      · subst j; exact (hc ⟨l, (hU l hl).symm.trans (he.symm.trans hi)⟩).elim
      · subst l; exact (hc ⟨j, (hU j hj).symm.trans (he.trans hi)⟩).elim
      · exact h.2.1 ((hU j hj).symm.trans (he.trans (hU l hl)))
    · intro j l he
      change L.mat (R j) (U j) = L.mat (R l) (U l) at he
      by_cases hj : j = i <;> by_cases hl : l = i
      · exact hj.trans hl.symm
      · subst j; rw [hi, hU l hl] at he; exact (hx ⟨l,he.symm⟩).elim
      · subst l; rw [hi, hU j hj] at he; exact (hx ⟨j,he⟩).elim
      · rw [hU j hj,hU l hl] at he; exact h.2.2 he
  apply extend rep hr
  · rintro ⟨j,hj⟩
    by_cases he : j = i
    · subst j; exact hc ⟨i,hj.symm.trans hi⟩
    · exact he (h.2.1 ((hU j he).symm.trans hj))
  · rintro ⟨j,hj⟩
    change L.mat (R j) (U j) = _ at hj
    by_cases he : j = i
    · subst j; rw [hi] at hj; exact hne hj
    · rw [hU j he] at hj; exact hy ⟨j,hj⟩

end LatinGreedy
#print axioms LatinGreedy.half_bound

#print axioms LatinGreedy.rectangle_exchange
