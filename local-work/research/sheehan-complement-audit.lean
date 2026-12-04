import OMAReductions.R_LovaszPlummerConjecture_sheehan_conjecture_R1
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

namespace OMA.SheehanComplement

open SimpleGraph LovaszPlummerConjecture
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {v : V}

abbrev residual (c : G.Walk v v) : SimpleGraph V := G \ c.toSubgraph.spanningCoe

/-- Removing the edges of a spanning cycle from a quartic graph leaves degree two. -/
theorem residual_degree (c : G.Walk v v) (hc : IsHamiltonianCycle G c)
    (h4 : ∀ u, G.degree u = 4) (u : V) : (residual c).degree u = 2 := by
  classical
  have hdeg : c.toSubgraph.spanningCoe.degree u = 2 := by
    rw [← card_neighborSet_eq_degree, ← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact hc.1.ncard_neighborSet_toSubgraph_eq_two (hc.2 u)
  have hsub : c.toSubgraph.spanningCoe.neighborFinset u ⊆ G.neighborFinset u := by
    intro w hw
    exact (mem_neighborFinset _ _ _).2
      (c.toSubgraph.spanningCoe_le ((mem_neighborFinset _ _ _).1 hw))
  change ((G \ c.toSubgraph.spanningCoe).neighborFinset u).card = 2
  rw [neighborFinset_sdiff, Finset.card_sdiff_of_subset hsub,
    card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, h4, hdeg]

private theorem residual_avoid (c : G.Walk v v) {e : Sym2 V}
    (he : e ∈ (residual c).edgeSet) : e ∉ c.edges := by
  rw [edgeSet_sdiff, Subgraph.edgeSet_spanningCoe] at he
  exact fun h => he.2 (c.mem_edges_toSubgraph.mpr h)

/-- If the remaining 2-factor is connected, it is itself a second Hamiltonian cycle. -/
theorem second_cycle_of_residual_connected (c : G.Walk v v) (hc : IsHamiltonianCycle G c)
    (h4 : ∀ u, G.degree u = 4) (hconn : (residual c).Connected) :
    ∃ c' : G.Walk v v, IsHamiltonianCycle G c' ∧
      c'.edges.toFinset ≠ c.edges.toFinset := by
  classical
  let H := residual c
  have hH : H ≤ G := sdiff_le
  have hcyc : H.IsCycles := by
    intro u _
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, card_neighborSet_eq_degree]
    exact residual_degree c hc h4 u
  have hn : (H.neighborSet v).Nonempty :=
    (H.degree_pos_iff_exists_adj v).mp (by rw [residual_degree c hc h4 v]; decide)
  obtain ⟨d, hd, hverts⟩ :=
    hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (show v ∈ (H.connectedComponentMk v).supp from rfl) hn
  have hEdges : ∀ f, f ∈ d.edges → f ∈ G.edgeSet :=
    fun _ hf => edgeSet_mono hH (d.edges_subset_edgeSet hf)
  refine ⟨d.transfer G hEdges, ⟨hd.transfer hEdges, ?_⟩, ?_⟩
  · intro u
    rw [Walk.support_transfer, ← Walk.mem_verts_toSubgraph, hverts]
    exact ConnectedComponent.sound (hconn u v)
  · intro heq
    obtain ⟨e, he, -⟩ :=
      (Walk.mem_support_iff_exists_mem_edges_of_not_nil hd.not_nil).mp d.start_mem_support
    have hmem : e ∈ (d.transfer G hEdges).edges.toFinset := by
      simpa only [List.mem_toFinset, Walk.edges_transfer] using he
    rw [heq, List.mem_toFinset] at hmem
    exact residual_avoid c (d.edges_subset_edgeSet he) hmem

/-- The no-matching premise in H2 gives a Tutte violator in the remaining graph. -/
theorem residual_has_tutte_violator (c : G.Walk v v) (hc : IsHamiltonianCycle G c)
    (hno : ¬ ∃ (M : SimpleGraph V) (e : Sym2 V),
      M ≤ G ∧ e ∈ c.edges ∧ (∀ u, M.degree u ≤ 1) ∧
        (∀ u, M.degree u = 0 → u ∈ e) ∧ (∀ f ∈ c.edges, f ∉ M.edgeSet)) :
    ∃ S : Set V, (residual c).IsTutteViolator S := by
  classical
  by_contra! h
  obtain ⟨M, hM⟩ := SimpleGraph.tutte.mpr h
  obtain ⟨e, he, -⟩ :=
    (Walk.mem_support_iff_exists_mem_edges_of_not_nil hc.1.not_nil).mp c.start_mem_support
  have hdegree (u : V) : M.spanningCoe.degree u = 1 := by
    rw [Subgraph.degree_spanningCoe]
    exact (Subgraph.isPerfectMatching_iff_forall_degree.mp hM) u
  apply hno
  refine ⟨M.spanningCoe, e, M.spanningCoe_le.trans sdiff_le, he,
    fun u => (hdegree u).le, ?_, ?_⟩
  · intro u hu
    rw [hdegree u] at hu
    contradiction
  · intro f hf hm
    exact residual_avoid c (edgeSet_mono M.spanningCoe_le hm) hf

end OMA.SheehanComplement
#print axioms OMA.SheehanComplement.residual_degree
#print axioms OMA.SheehanComplement.second_cycle_of_residual_connected
#print axioms OMA.SheehanComplement.residual_has_tutte_violator
