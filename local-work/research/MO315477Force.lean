import Mathlib

/-! Source: https://mathoverflow.net/questions/315477 -/

namespace OMA.S_mo_315477

abbrev Grid (m n : ℕ) := Fin (m + 2) × Fin (n + 2)

def Adjacent {m n : ℕ} (x y : Grid m n) : Prop :=
  (x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)) ∨
  (x.2 = y.2 ∧ (x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val))

noncomputable def evenSubsets (m n k : ℕ) : Finset (Finset (Grid m n)) := by
  classical
  exact ((Finset.univ : Finset (Grid m n)).powersetCard k).filter fun s =>
    ∀ x ∈ s, Even (s.filter (Adjacent x)).card

end OMA.S_mo_315477

namespace GridCode
open OMA.S_mo_315477 Finset

def row {m n : ℕ} (s : Finset (Grid m n)) (i : ℕ) (c : Fin (n + 2)) : Bool :=
  if hi : i < m + 2 then decide ((⟨i, hi⟩, c) ∈ s) else false

open scoped Classical in
theorem row_forced {m n : ℕ} {s t : Finset (Grid m n)}
    (hs : ∀ x ∈ s, Even (s.filter (Adjacent x)).card)
    (ht : ∀ x ∈ t, Even (t.filter (Adjacent x)).card)
    (i : ℕ) (c : Fin (n + 2)) (hi : i + 1 < m + 2)
    (hrows : ∀ j ≤ i, row s j = row t j) (hc : row s i c = true) :
    row s (i + 1) c = row t (i + 1) c := by
  classical
  have hi' : i < m + 2 := by omega
  let x : Grid m n := (⟨i, hi'⟩, c)
  let z : Grid m n := (⟨i + 1, hi⟩, c)
  have hprev (y : Grid m n) (hy : y.1.val ≤ i) : y ∈ s ↔ y ∈ t := by
    have h : (row s y.1.val y.2 = true) ↔ (row t y.1.val y.2 = true) := by
      rw [hrows _ hy]
    simpa [row, y.1.isLt] using h
  have hxs : x ∈ s := by simpa [row, hi', x] using hc
  have hxt : x ∈ t := (hprev x le_rfl).mp hxs
  have hxz : Adjacent x z := Or.inr ⟨rfl, Or.inl rfl⟩
  let A := s.filter (Adjacent x)
  let B := t.filter (Adjacent x)
  have herase : A.erase z = B.erase z := by
    ext y
    by_cases hyz : y = z
    · simp [hyz]
    by_cases hxy : Adjacent x y
    · have hle : y.1.val ≤ i := by
        rcases hxy with ⟨h, _⟩ | ⟨h₂, h₁ | h₁⟩
        · exact le_of_eq (congrArg Fin.val h).symm
        · exact (hyz (Prod.ext (Fin.ext h₁.symm) h₂.symm)).elim
        · change y.1.val + 1 = i at h₁
          omega
      simp [A, B, hyz, hxy, hprev y hle]
    · simp [A, B, hyz, hxy]
  have force (U V : Finset (Grid m n)) (he : U.erase z = V.erase z)
      (eu : Even U.card) (ev : Even V.card) : z ∈ U → z ∈ V := by
    intro hu
    by_contra hv
    have hcard := Finset.card_erase_add_one hu
    rw [he, Finset.erase_eq_of_notMem hv] at hcard
    obtain ⟨a, ha⟩ := eu
    obtain ⟨b, hb⟩ := ev
    omega
  have hz : z ∈ s ↔ z ∈ t := by
    have hab : z ∈ A ↔ z ∈ B :=
      ⟨force A B herase (hs x hxs) (ht x hxt), force B A herase.symm (ht x hxt) (hs x hxs)⟩
    simpa [A, B, hxz] using hab
  simp only [row, dif_pos hi]
  change decide (z ∈ s) = decide (z ∈ t)
  simp [hz]

end GridCode
