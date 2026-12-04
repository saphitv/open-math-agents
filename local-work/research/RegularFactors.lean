import OMAReductions.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Hall

/-! Spanning regular factors of finite regular bipartite graphs. -/
open Finset SimpleGraph
open scoped Classical

namespace RegularFactors

lemma regular_hall {V : Type*} [Fintype V] (B : SimpleGraph V) {d : ℕ}
    (reg : B.IsRegularOfDegree d) (hd : 0 < d) (s : Set V) :
    s.ncard ≤ (⋃ x ∈ s, B.neighborSet x).ncard := by
  let t := ⋃ x ∈ s, B.neighborSet x
  change s.ncard ≤ t.ncard
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  apply Nat.le_of_mul_le_mul_right _ hd
  apply Finset.card_mul_le_card_mul B.Adj
  · intro v hv
    have h : t.toFinset.bipartiteAbove B.Adj v = B.neighborFinset v := by
      ext w
      simp only [mem_bipartiteAbove, Set.mem_toFinset, mem_neighborFinset]
      exact ⟨And.right, fun a => ⟨Set.mem_iUnion₂.mpr ⟨v, Set.mem_toFinset.mp hv, a⟩, a⟩⟩
    rw [h, card_neighborFinset_eq_degree, reg v]
  · intro w _
    rw [← reg w, ← card_neighborFinset_eq_degree]
    apply Finset.card_le_card
    intro v hv
    exact (B.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hv).2.symm

lemma regular_step {V : Type*} [Fintype V] (B : SimpleGraph V) (bip : B.IsBipartite) {d : ℕ}
    (reg : B.IsRegularOfDegree (d + 1)) : ∃ H ≤ B, H.IsRegularOfDegree d := by
  obtain ⟨s, t, part⟩ := bip.exists_isBipartiteWith
  obtain ⟨M, hM⟩ := exists_isPerfectMatching_of_forall_ncard_le part
    (regular_hall B reg (Nat.succ_pos _))
  let P := M.spanningCoe
  have sub : P ≤ B := M.spanningCoe_le
  have one : P.IsRegularOfDegree 1 := by
    intro v
    exact (M.degree_spanningCoe v).trans ((Subgraph.isPerfectMatching_iff_forall_degree.mp hM) v)
  refine ⟨B \ P, sdiff_le, fun v => ?_⟩
  have diff : (B \ P).neighborFinset v = B.neighborFinset v \ P.neighborFinset v := by
    ext w
    simp
  have hc := congrArg Finset.card diff
  rw [Finset.card_sdiff_of_subset
    (show P.neighborFinset v ⊆ B.neighborFinset v from fun w hw => (B.mem_neighborFinset _ _).mpr
      (sub ((P.mem_neighborFinset _ _).mp hw)))] at hc
  simp only [card_neighborFinset_eq_degree, reg.degree_eq, one.degree_eq, Nat.add_sub_cancel] at hc
  convert! hc using 1
  congr 1
  exact Subsingleton.elim _ _

lemma regular_factor {V : Type*} [Fintype V] (B : SimpleGraph V) (bip : B.IsBipartite)
    {d : ℕ} (reg : B.IsRegularOfDegree d) (r : ℕ) (hr : r ≤ d) :
    ∃ H ≤ B, H.IsRegularOfDegree r := by
  induction d, hr using Nat.le_induction generalizing B with
  | base => exact ⟨B, le_rfl, reg⟩
  | succ d _ ih =>
    obtain ⟨C, sub, creg⟩ := regular_step B bip reg
    obtain ⟨H, hsub, hreg⟩ := ih C (Colorable.of_hom (Hom.ofLE sub) bip) creg
    exact ⟨H, hsub.trans sub, hreg⟩

#print axioms regular_factor
end RegularFactors
