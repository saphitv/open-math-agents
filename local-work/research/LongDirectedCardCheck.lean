import Mathlib

/-!
# Long directed cycles in diregular digraphs

Source: https://www.openproblemgarden.org/op/long_directed_cycles_in_digraph_with_minimum_in_and_out_degree
Credit: @LAPRAI

*Reference:* B. Jackson, Long paths and cycles in oriented graphs, J. Graph Theory 5 (1981),
145–157.

Conjecture (Jackson): every strong oriented graph in which each vertex has indegree and outdegree
at least `d` contains a directed cycle of length at least `2d + 1`.

## Encoding

* An oriented graph is a finite Mathlib `Digraph V` with no pair of opposite arcs
  (`u → v` and `v → u`), hence in particular no loops.
* *Strong* (strongly connected): every vertex reaches every other vertex by a directed walk.
* `d ≥ 1` and a nonempty vertex set: for `d = 0` a single vertex is a strong oriented graph with
  no cycle, and the empty graph satisfies every hypothesis vacuously, so the source's statement
  is about positive `d` and graphs with vertices.
* A directed cycle of length `k` is an injective sequence `c 0, …, c (k-1)` of vertices with an
  arc from each `c i` to `c (i + 1 mod k)`.
-/

namespace OMA.S_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree

/-- An oriented graph: no two opposite arcs (so also no loops). -/
def IsOriented {V : Type} (G : Digraph V) : Prop :=
  ∀ u v, G.Adj u v → ¬ G.Adj v u

/-- A strongly connected digraph: every vertex reaches every vertex along arcs. -/
def IsStrong {V : Type} (G : Digraph V) : Prop :=
  ∀ u v, Relation.ReflTransGen G.Adj u v

/-- The outdegree of `v`. -/
def outdegree {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  (Finset.univ.filter (fun w => G.Adj v w)).card

/-- The indegree of `v`. -/
def indegree {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  (Finset.univ.filter (fun w => G.Adj w v)).card

/-- `G` has a directed cycle of length exactly `k`. -/
def HasDirectedCycleOfLength {V : Type} (G : Digraph V) (k : ℕ) : Prop :=
  ∃ c : Fin k → V, Function.Injective c ∧ ∀ i : Fin k, G.Adj (c i) (c (finRotate k i))


end OMA.S_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree
namespace OMA.S_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree

/-- The two neighbourhoods of a vertex in an oriented graph are disjoint and
both exclude the vertex. -/
theorem card_at_least_twice_degree {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] (d : ℕ) (hor : IsOriented G)
    (hdeg : ∀ v, d ≤ indegree G v ∧ d ≤ outdegree G v) :
    2 * d + 1 ≤ Fintype.card V := by
  classical
  let v : V := Classical.choice (inferInstance : Nonempty V)
  let inn := Finset.univ.filter fun w => G.Adj w v
  let out := Finset.univ.filter fun w => G.Adj v w
  have hd : Disjoint inn out := by
    refine Finset.disjoint_left.mpr ?_
    intro w hw hw'
    exact hor w v (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hw').2
  have hn : v ∉ inn ∪ out := by
    intro hv
    have hloop : G.Adj v v := by
      rcases Finset.mem_union.mp hv with hi | ho
      · exact (Finset.mem_filter.mp hi).2
      · exact (Finset.mem_filter.mp ho).2
    exact hor v v hloop hloop
  have hc : (insert v (inn ∪ out)).card ≤ Finset.univ.card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_insert_of_notMem hn, Finset.card_union_of_disjoint hd, Finset.card_univ] at hc
  have hi : d ≤ inn.card := (hdeg v).1
  have ho : d ≤ out.card := (hdeg v).2
  omega

/-- At the minimum possible order, every pair of distinct vertices is adjacent
in one direction. -/
theorem adjacent_at_minimum_order {V : Type} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] (d : ℕ) (hor : IsOriented G)
    (hdeg : ∀ v, d ≤ indegree G v ∧ d ≤ outdegree G v)
    (hcard : Fintype.card V = 2 * d + 1) (v w : V) (hvw : v ≠ w) :
    G.Adj v w ∨ G.Adj w v := by
  classical
  let inn := Finset.univ.filter fun x => G.Adj x v
  let out := Finset.univ.filter fun x => G.Adj v x
  have hd : Disjoint inn out := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    exact hor x v (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hx').2
  have hn : v ∉ inn ∪ out := by
    intro hv
    have hloop : G.Adj v v := by
      rcases Finset.mem_union.mp hv with hi | ho
      · exact (Finset.mem_filter.mp hi).2
      · exact (Finset.mem_filter.mp ho).2
    exact hor v v hloop hloop
  have hi : d ≤ inn.card := (hdeg v).1
  have ho : d ≤ out.card := (hdeg v).2
  have hle : (Finset.univ : Finset V).card ≤ (insert v (inn ∪ out)).card := by
    rw [Finset.card_insert_of_notMem hn, Finset.card_union_of_disjoint hd, Finset.card_univ, hcard]
    omega
  have hall := Finset.eq_of_subset_of_card_le (Finset.subset_univ (insert v (inn ∪ out))) hle
  have hw : w ∈ insert v (inn ∪ out) := by rw [hall]; exact Finset.mem_univ w
  rcases Finset.mem_union.mp ((Finset.mem_insert.mp hw).resolve_left (Ne.symm hvw)) with h | h
  · exact Or.inr (Finset.mem_filter.mp h).2
  · exact Or.inl (Finset.mem_filter.mp h).2

end OMA.S_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree

#print axioms OMA.S_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree.adjacent_at_minimum_order
