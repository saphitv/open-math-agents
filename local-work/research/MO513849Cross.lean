import OMAStatements.S_mo_513849

open OMA.S_mo_513849
open scoped BigOperators
namespace PaletteRamsey

abbrev Word (k : ℕ) := Fin k → Fin 3
def palette {k : ℕ} (u : Word k) : Finset (Fin k) := Finset.univ.filter (fun i => u i = 2)
def layer (k t : ℕ) := {u : Word k // (palette u).card = t}

private def differenceIndex {k : ℕ} (hk : 0 < k) (s t : Finset (Fin k)) : Fin k :=
  if h : (s \ t).Nonempty then (s \ t).min' h else ⟨0, hk⟩

private theorem differenceIndex_spec {k : ℕ} (hk : 0 < k) {s t : Finset (Fin k)}
    (h : ¬ s ⊆ t) : differenceIndex hk s t ∈ s ∧ differenceIndex hk s t ∉ t := by
  have ht := Finset.sdiff_nonempty.mpr h
  unfold differenceIndex
  rw [dif_pos ht]
  exact Finset.mem_sdiff.mp (Finset.min'_mem _ _)

private def crossSide {k : ℕ} (a b : Fin k) (x y : Fin 3) : Fin k :=
  if x = y then min a b else max a b

private theorem crossSide_comm {k : ℕ} (a b : Fin k) (x y : Fin 3) :
    crossSide a b x y = crossSide b a y x := by
  by_cases h : x = y
  · subst y
    simp [crossSide, min_comm]
  · simp [crossSide, h, Ne.symm h, max_comm]

def cross {k : ℕ} (hk : 0 < k) (u v : Word k) : Fin k :=
  let a := differenceIndex hk (palette v) (palette u)
  let b := differenceIndex hk (palette u) (palette v)
  crossSide a b (u a) (v b)

private theorem ternary_eq_of_bit (x x' y : Fin 3) :
    x ≠ 2 → x' ≠ 2 → y ≠ 2 → ((x = y) ↔ (x' = y)) → x' = x := by
  revert x x' y
  decide

theorem cross_exists (k : ℕ) (hk : 0 < k) :
    ∃ C : Word k → Word k → Fin k, ∀ u v,
      (¬ palette u ⊆ palette v) → (¬ palette v ⊆ palette u) →
      C u v = C v u ∧ ((u (C u v) = 2) ↔ v (C u v) ≠ 2) ∧
        (∀ u', palette u' = palette u → C u' v = C u v →
          u (C u v) ≠ 2 → u' (C u v) = u (C u v)) := by
  refine ⟨cross hk, ?_⟩
  intro u v huv hvu
  let a := differenceIndex hk (palette v) (palette u)
  let b := differenceIndex hk (palette u) (palette v)
  have ha : v a = 2 ∧ u a ≠ 2 := by
    simpa [palette, a] using differenceIndex_spec hk hvu
  have hb : u b = 2 ∧ v b ≠ 2 := by
    simpa [palette, b] using differenceIndex_spec hk huv
  have hab : a ≠ b := fun e => ha.2 (e ▸ hb.1)
  change crossSide a b (u a) (v b) = crossSide b a (v b) (u a) ∧ _
  refine ⟨crossSide_comm .., ?_, ?_⟩
  · change (u (crossSide a b (u a) (v b)) = 2 ↔ v (crossSide a b (u a) (v b)) ≠ 2)
    rcases lt_or_gt_of_ne hab with h | h <;>
      by_cases e : u a = v b <;>
      simp [crossSide, e, h.le, ha, hb]
  · intro u' hp he hc
    have ha' : u' a ≠ 2 := by
      have h : a ∉ palette u' := by
        rw [hp]
        simpa [palette] using ha.2
      simpa [palette] using h
    simp only [cross, hp] at he
    change crossSide a b (u' a) (v b) = crossSide a b (u a) (v b) at he
    change u (crossSide a b (u a) (v b)) ≠ 2 at hc
    change u' (crossSide a b (u a) (v b)) = u (crossSide a b (u a) (v b))
    have hequiv : (u a = v b) ↔ (u' a = v b) := by
      rcases lt_or_gt_of_ne hab with h | h <;>
        by_cases e : u a = v b <;> by_cases e' : u' a = v b <;>
        simp_all [crossSide, h.le]
    have heqa := ternary_eq_of_bit (u a) (u' a) (v b) ha.2 ha' hb.2 hequiv
    rcases lt_or_gt_of_ne hab with h | h <;> by_cases e : u a = v b <;>
      simp_all [crossSide, h.le]

end PaletteRamsey
