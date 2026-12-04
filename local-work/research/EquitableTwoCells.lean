import Mathlib

namespace OMA.EquitableTwoCells
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def cross (s : Finset V) (v : V) : ℕ :=
  ((G.neighborFinset v).filter fun w => (v ∈ s) ≠ (w ∈ s)).card

def ConstantAcross (s : Finset V) : Prop :=
  ∀ u v, (u ∈ s ↔ v ∈ s) → cross G s u = cross G s v

def indicator (s : Finset V) (v : V) : ℤ := if v ∈ s then 1 else 0

def lap (f : V → ℤ) (v : V) : ℤ := ∑ w ∈ G.neighborFinset v, (f v - f w)

lemma lap_indicator (s : Finset V) (v : V) :
    lap G (indicator s) v = if v ∈ s then (cross G s v : ℤ) else -(cross G s v : ℤ) := by
  classical
  by_cases hv : v ∈ s
  · simp only [lap, indicator, if_pos hv, cross]
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    apply sum_congr rfl
    intro w _
    by_cases hw : w ∈ s <;> simp [hv, hw]
  · simp only [lap, indicator, if_neg hv, cross]
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter, ← sum_neg_distrib]
    apply sum_congr rfl
    intro w _
    by_cases hw : w ∈ s <;> simp [hv, hw]

/-- Exactly the condition that the span of the indicator and the constant
vector is invariant under the Laplacian. -/
theorem constantAcross_iff_affine (s : Finset V) (hs : s.Nonempty)
    (hc : sᶜ.Nonempty) :
    ConstantAcross G s ↔ ∃ a b : ℕ, ∀ v,
      lap G (indicator s) v = ((a : ℤ) + b) * indicator s v - b := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := hs
    obtain ⟨w, hw⟩ := hc
    have hw' := mem_compl.mp hw
    refine ⟨cross G s u, cross G s w, fun v => ?_⟩
    by_cases hv : v ∈ s
    · rw [lap_indicator, if_pos hv, h v u (by simp [hv, hu])]
      simp [indicator, hv]
    · rw [lap_indicator, if_neg hv, h v w (by simp [hv, hw'])]
      simp [indicator, hv]
  · rintro ⟨a,b,h⟩ u v he
    have hu := h u
    have hv := h v
    rw [lap_indicator] at hu hv
    by_cases hsu : u ∈ s
    · have hsv := he.mp hsu
      simp [hsu, hsv, indicator] at hu hv
      omega
    · have hsv := mt he.mpr hsu
      simp [hsu, hsv, indicator] at hu hv
      omega

/-- Equitability of the two cells, stated in terms of the number of neighbors
in either cell rather than just neighbors on the other side. -/
def Equitable (s : Finset V) : Prop := ∀ u v, (u ∈ s ↔ v ∈ s) →
  ((G.neighborFinset u).filter (· ∈ s)).card = ((G.neighborFinset v).filter (· ∈ s)).card ∧
  ((G.neighborFinset u).filter (· ∉ s)).card = ((G.neighborFinset v).filter (· ∉ s)).card

theorem equitable_iff_constantAcross (s : Finset V) {d : ℕ}
    (reg : ∀ v, G.degree v = d) : Equitable G s ↔ ConstantAcross G s := by
  have count (u : V) :
      ((G.neighborFinset u).filter (· ∈ s)).card +
      ((G.neighborFinset u).filter (· ∉ s)).card = d := by
    rw [card_filter_add_card_filter_not, G.card_neighborFinset_eq_degree, reg]
  constructor
  · intro h u v he
    obtain ⟨h₁,h₂⟩ := h u v he
    by_cases hu : u ∈ s
    · simpa [cross, hu, he.mp hu] using h₂
    · simpa [cross, hu, mt he.mpr hu] using h₁
  · intro h u v he
    have h' := h u v he
    have c₁ := count u
    have c₂ := count v
    by_cases hu : u ∈ s
    · have e : ((G.neighborFinset u).filter (· ∉ s)).card =
          ((G.neighborFinset v).filter (· ∉ s)).card := by simpa [cross, hu, he.mp hu] using h'
      exact ⟨by omega, e⟩
    · have e : ((G.neighborFinset u).filter (· ∈ s)).card =
          ((G.neighborFinset v).filter (· ∈ s)).card := by simpa [cross, hu, mt he.mpr hu] using h'
      exact ⟨e, by omega⟩


omit [DecidableEq V] in
lemma lap_affine (f : V → ℤ) (a b : ℤ) (v : V) :
    lap G (fun w => a * f w + b) v = a * lap G f v := by
  unfold lap
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  ring

open Matrix in
lemma lapMatrix_eq_lap (f : V → ℤ) (v : V) : (G.lapMatrix ℤ *ᵥ f) v = lap G f v := by
  rw [G.lapMatrix_mulVec_apply, lap, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, G.card_neighborFinset_eq_degree]

/-- For a two-cell partition of a regular graph, equitability holds if and
only if its cells are the two distinct levels of an integer Laplacian eigenvector. -/
theorem equitable_iff_two_levels (s : Finset V) (hs : s.Nonempty)
    (hc : sᶜ.Nonempty) {d : ℕ} (reg : ∀ v, G.degree v = d) :
    Equitable G s ↔ ∃ a b eigen : ℤ, a ≠ 0 ∧
      ∀ v, lap G (fun w => a * indicator s w + b) v = eigen * (a * indicator s v + b) := by
  rw [equitable_iff_constantAcross G s reg]
  constructor
  · intro h
    obtain ⟨p, q, h⟩ := (constantAcross_iff_affine G s hs hc).mp h
    by_cases hpq : (p : ℤ) + q = 0
    · have hq : (q : ℤ) = 0 := by omega
      refine ⟨1, 0, 0, by decide, fun v => ?_⟩
      rw [lap_affine, h, hpq, hq]
      ring
    · refine ⟨(p : ℤ)+q, -(q : ℤ), (p : ℤ)+q, hpq, fun v => ?_⟩
      rw [lap_affine, h]
      ring
  · rintro ⟨a,b,eigen,ha,h⟩ u v he
    have hu := h u
    have hv := h v
    have eq : indicator s u = indicator s v := by
      by_cases hh : u ∈ s
      · simp [indicator, hh, he.mp hh]
      · simp [indicator, hh, mt he.mpr hh]
    rw [lap_affine, eq] at hu
    rw [lap_affine] at hv
    have leq := mul_left_cancel₀ ha (hu.trans hv.symm)
    rw [lap_indicator, lap_indicator] at leq
    by_cases hh : u ∈ s
    · simpa [hh, he.mp hh] using leq
    · simpa [hh, mt he.mpr hh] using leq


/-- Counting the crossing edges from their two ends forces this balance. -/
lemma cross_balance (s : Finset V) {p q : ℕ}
    (hp : ∀ v ∈ s, cross G s v = p) (hq : ∀ v ∉ s, cross G s v = q) :
    s.card * p = sᶜ.card * q := by
  classical
  calc
    _ = ∑ v ∈ s, (sᶜ.bipartiteAbove G.Adj v).card := by
      rw [← Finset.sum_const_nat]
      intro v hv
      rw [← hp v hv]
      congr 1
      ext w
      simp [G.mem_neighborFinset, hv, and_comm]
    _ = ∑ w ∈ sᶜ, (s.bipartiteBelow G.Adj w).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
    _ = _ := by
      apply Finset.sum_const_nat
      intro w hw
      have hn := mem_compl.mp hw
      rw [← hq w hn]
      congr 1
      ext v
      simp [G.mem_neighborFinset, hn, G.adj_comm, and_comm]


open Matrix in
/-- The same characterization using the integer adjacency matrix. -/
theorem equitable_iff_adjacency (s : Finset V) (hs : s.Nonempty)
    (hc : sᶜ.Nonempty) {d : ℕ} (reg : ∀ v, G.degree v = d) :
    Equitable G s ↔ ∃ a b eigen : ℤ, a ≠ 0 ∧
      ∀ v, (G.adjMatrix ℤ *ᵥ (fun w => a * indicator s w + b)) v =
        eigen * (a * indicator s v + b) := by
  rw [equitable_iff_two_levels G s hs hc reg]
  have rel (f : V → ℤ) (v : V) : lap G f v = (d : ℤ) * f v - (G.adjMatrix ℤ *ᵥ f) v := by
    rw [← lapMatrix_eq_lap, G.lapMatrix_mulVec_apply, G.adjMatrix_mulVec_apply, reg]
  constructor <;> rintro ⟨a,b,e,ha,he⟩
  · refine ⟨a,b,(d : ℤ)-e,ha,fun v => ?_⟩
    specialize he v
    rw [rel] at he
    linarith
  · refine ⟨a,b,(d : ℤ)-e,ha,fun v => ?_⟩
    rw [rel, he]
    ring

end OMA.EquitableTwoCells
#print axioms OMA.EquitableTwoCells.constantAcross_iff_affine
#print axioms OMA.EquitableTwoCells.equitable_iff_constantAcross
#print axioms OMA.EquitableTwoCells.equitable_iff_two_levels
#print axioms OMA.EquitableTwoCells.cross_balance
#print axioms OMA.EquitableTwoCells.equitable_iff_adjacency
