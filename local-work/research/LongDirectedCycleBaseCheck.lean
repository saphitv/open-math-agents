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

namespace OMA.LongDirectedCycleBase

open OMA.S_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree

private def IsPath {V : Type} (G : Digraph V) (n : ℕ) (p : Fin (n + 1) → V) : Prop :=
  Function.Injective p ∧
    ∀ i j : Fin (n + 1), (j : ℕ) = (i : ℕ) + 1 → G.Adj (p i) (p j)

private theorem extendPath {V : Type} {G : Digraph V} {n : ℕ} {p : Fin (n + 1) → V}
    (hp : IsPath G n p) {x : V} (hx : ∀ i, p i ≠ x) (hedge : G.Adj (p (Fin.last n)) x) :
    IsPath G (n + 1) (Fin.snoc p x) := by
  refine ⟨?_, ?_⟩
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases (fun _ => rfl) (fun j h => ?_) j
      exact False.elim (hx j (by simpa using h.symm))
    · refine Fin.lastCases (fun h => ?_) (fun j h => ?_) j
      · exact False.elim (hx i (by simpa using h))
      · exact congrArg Fin.castSucc (hp.1 (by simpa using h))
  · intro i j h
    have hjb := j.isLt
    let i' : Fin (n + 1) := ⟨i.val, by omega⟩
    have hieq : i'.castSucc = i := rfl
    rw [← hieq, Fin.snoc_castSucc]
    by_cases hj : (j : ℕ) = n + 1
    · have hjeq : j = Fin.last (n + 1) := Fin.ext hj
      have hilast : i' = Fin.last n := Fin.ext (by change (i : ℕ) = n; omega)
      rw [hjeq, Fin.snoc_last, hilast]
      exact hedge
    · let j' : Fin (n + 1) := ⟨j.val, by omega⟩
      have hjeq : j'.castSucc = j := rfl
      rw [← hjeq, Fin.snoc_castSucc]
      exact hp.2 i' j' h

/-- Positive minimum outdegree in a finite oriented graph forces a cycle of length at least
the minimum outdegree plus two. -/
theorem cycle_of_min_outdegree {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d) (hor : IsOriented G)
    (hout : ∀ v, d ≤ outdegree G v) :
    ∃ k, d + 2 ≤ k ∧ HasDirectedCycleOfLength G k := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  let P : ℕ → Prop := fun n => ∃ p : Fin (n + 1) → V, IsPath G n p
  have hzero : P 0 := by
    refine ⟨fun _ => v, fun i j _ => Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega), ?_⟩
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    omega
  let n := Nat.findGreatest P (Fintype.card V)
  obtain ⟨p, hp⟩ : P n := Nat.findGreatest_spec (Nat.zero_le _) hzero
  let w := p (Fin.last n)
  have hneighbor : ∀ x, G.Adj w x → ∃ i, p i = x := by
    intro x hx
    by_contra hx'
    have hext := extendPath hp (fun i hi => hx' ⟨i, hi⟩) hx
    have hsize := Fintype.card_le_of_injective _ hext.1
    rw [Fintype.card_fin] at hsize
    have hmax : n + 1 ≤ n :=
      Nat.le_findGreatest (by omega : n + 1 ≤ Fintype.card V) ⟨_, hext⟩
    omega
  let s : Finset (Fin (n + 1)) := Finset.univ.filter (fun i => G.Adj w (p i))
  have hmem : ∀ i, i ∈ s ↔ G.Adj w (p i) := by intro i; simp [s]
  have hcard : s.card = outdegree G w := by
    have himage : s.image p = Finset.univ.filter (fun x => G.Adj w x) := by
      ext x
      simp only [Finset.mem_image, hmem, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hx
        obtain ⟨i, hi⟩ := hneighbor x hx
        exact ⟨i, hi ▸ hx, hi⟩
    rw [← Finset.card_image_of_injective s hp.1, himage]
    rfl
  have hcount : d ≤ s.card := hcard.symm ▸ hout w
  have hs : s.Nonempty := Finset.card_pos.mp (by omega)
  let j := s.min' hs
  have hj : j ∈ s := Finset.min'_mem s hs
  have hjmin (i : Fin (n + 1)) (hi : i ∈ s) : (j : ℕ) ≤ (i : ℕ) :=
    Finset.min'_le s i hi
  -- The last and penultimate vertices are excluded by orientedness.
  have hbefore (i : Fin (n + 1)) (hi : i ∈ s) : (i : ℕ) + 1 < n := by
    have hadj := (hmem i).mp hi
    have hib := i.isLt
    by_contra h
    by_cases hi' : (i : ℕ) = n
    · have hilast : i = Fin.last n := Fin.ext hi'
      rw [hilast] at hadj
      exact hor w w hadj hadj
    · have hstep : G.Adj (p i) w := hp.2 i (Fin.last n) (by change n = (i : ℕ) + 1; omega)
      exact hor w (p i) hadj hstep
  have hcapacity : s.card ≤ n - (j : ℕ) - 1 := by
    let f : s → Fin (n - (j : ℕ) - 1) := fun i =>
      ⟨(i.val : ℕ) - (j : ℕ), by
        have hb := hbefore i.val i.property
        have hm := hjmin i.val i.property
        omega⟩
    have hf : Function.Injective f := by
      intro i l h
      apply Subtype.ext
      apply Fin.ext
      have hval := congrArg Fin.val h
      change (i.val : ℕ) - (j : ℕ) = (l.val : ℕ) - (j : ℕ) at hval
      have hi := hjmin i.val i.property
      have hl := hjmin l.val l.property
      omega
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf
  let m := n - (j : ℕ)
  have hsum : (j : ℕ) + m = n := by
    have hjb := j.isLt
    dsimp [m]
    omega
  let idx (i : Fin (m + 1)) : Fin (n + 1) :=
    ⟨(j : ℕ) + (i : ℕ), by have hib := i.isLt; omega⟩
  have hidx : Function.Injective idx := by
    intro i l h
    apply Fin.ext
    have hval := congrArg Fin.val h
    change (j : ℕ) + (i : ℕ) = (j : ℕ) + (l : ℕ) at hval
    omega
  refine ⟨m + 1, by omega, p ∘ idx, hp.1.comp hidx, ?_⟩
  intro i
  change G.Adj (p (idx i)) (p (idx (finRotate (m + 1) i)))
  by_cases hi : i = Fin.last m
  · subst i
    rw [finRotate_last]
    have hfirst : idx 0 = j := Fin.ext (by change (j : ℕ) + 0 = (j : ℕ); omega)
    have hlast : idx (Fin.last m) = Fin.last n := Fin.ext hsum
    rw [hfirst, hlast]
    exact (hmem j).mp hj
  · apply hp.2
    change (j : ℕ) + (finRotate (m + 1) i : ℕ) = (j : ℕ) + (i : ℕ) + 1
    rw [coe_finRotate_of_ne_last hi, Nat.add_assoc]

end OMA.LongDirectedCycleBase

#print axioms OMA.LongDirectedCycleBase.cycle_of_min_outdegree
