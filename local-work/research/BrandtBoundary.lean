import Mathlib

namespace OMA.BrandtBoundary

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The outside vertices adjacent to at least one vertex of the set. -/
def boundary (s : Finset V) : Finset V := s.biUnion (fun u => G.neighborFinset u) \ s

lemma mem_boundary {s : Finset V} {v : V} :
    v ∈ boundary G s ↔ (∃ u ∈ s, G.Adj u v) ∧ v ∉ s := by
  simp [boundary]

lemma boundary_insert {s : Finset V} {v : V} (hv : v ∈ boundary G s) :
    (boundary G (insert v s)).card + 2 ≤ (boundary G s).card + G.degree v := by
  classical
  obtain ⟨⟨u, hu, hadj⟩, _⟩ := (mem_boundary G).1 hv
  have hmem : u ∈ G.neighborFinset v := G.mem_neighborFinset _ _ |>.2 hadj.symm
  have inc : boundary G (insert v s) ⊆ (boundary G s).erase v ∪ (G.neighborFinset v).erase u := by
    intro z hz
    rcases (mem_boundary G).1 hz with ⟨⟨w, hw, h⟩, hn⟩
    have hzv : z ≠ v := fun e => hn (e ▸ mem_insert_self _ _)
    have hzs : z ∉ s := fun hs => hn (mem_insert_of_mem hs)
    rcases mem_insert.mp hw with rfl | hw
    · exact mem_union_right _ (mem_erase.mpr
        ⟨fun e => hzs (e.symm ▸ hu), (G.mem_neighborFinset _ _).2 h⟩)
    · exact mem_union_left _ (mem_erase.mpr
        ⟨hzv, (mem_boundary G).2 ⟨⟨w, hw, h⟩, hzs⟩⟩)
  have hc := (card_le_card inc).trans (card_union_le _ _)
  rw [card_erase_of_mem hv, card_erase_of_mem hmem, card_neighborFinset_eq_degree] at hc
  have p₁ : 0 < (boundary G s).card := card_pos.mpr ⟨v, hv⟩
  have p₂ : 0 < G.degree v := by
    rw [← card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨u, hmem⟩
  omega

lemma outside_neighbor (hG : G.Connected) {s : Finset V} (hs : s.Nonempty)
    (ht : s.card < Fintype.card V) : (boundary G s).Nonempty := by
  obtain ⟨u, hu⟩ := hs
  have comp : ((univ : Finset V) \ s).Nonempty := by
    apply card_pos.mp
    rw [card_sdiff_of_subset (subset_univ s), card_univ]
    omega
  obtain ⟨v, hv⟩ := comp
  obtain ⟨w⟩ := hG u v
  have crossing {a b : V} (p : G.Walk a b) : a ∈ s → b ∉ s → (boundary G s).Nonempty := by
    induction p with
    | nil => exact fun ha hn => (hn ha).elim
    | @cons a b c ab p ih =>
      intro ha hc
      by_cases hb : b ∈ s
      · exact ih hb hc
      · exact ⟨b, (mem_boundary G).2 ⟨⟨a, ha, ab⟩, hb⟩⟩
  exact crossing w hu (mem_sdiff.mp hv).2

/-- A nonempty starting set can be grown to any prescribed size. Each added
vertex increases the boundary by at most Δ−2. -/
lemma grow_boundary (hG : G.Connected) (D : ℕ) (hD : 2 ≤ D)
    (deg : ∀ v, G.degree v ≤ D) (s : Finset V) (hs : s.Nonempty)
    (j : ℕ) (hj : s.card + j ≤ Fintype.card V) :
    ∃ t : Finset V, s ⊆ t ∧ t.card = s.card + j ∧
      (boundary G t).card ≤ (boundary G s).card + (D - 2) * j := by
  induction j with
  | zero => exact ⟨s, Subset.rfl, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨t, st, ht, hb⟩ := ih (by omega)
    obtain ⟨v, hv⟩ := outside_neighbor G hG (hs.mono st) (by omega)
    have hn := ((mem_boundary G).1 hv).2
    have hi := boundary_insert G hv
    refine ⟨insert v t, st.trans (subset_insert _ _), by simp [hn, ht, Nat.add_assoc], ?_⟩
    rw [Nat.mul_succ]
    have hd := deg v
    omega


/-- Three parts suitable for the complement of a five-cycle blow-up: the
small part and the last part have no edges between them. -/
lemma separator_of_boundary (k : ℕ) (hV : Fintype.card V = 5*k)
    (s : Finset V) (hs : s.card = k) (hb : (boundary G s).card ≤ 2*k) :
    ∃ t u : Finset V, s.card = k ∧ t.card = 2*k ∧ u.card = 2*k ∧
      Disjoint s t ∧ Disjoint s u ∧ Disjoint t u ∧
      s ∪ t ∪ u = univ ∧ ∀ a ∈ s, ∀ b ∈ u, ¬ G.Adj a b := by
  classical
  have hsub : boundary G s ⊆ sᶜ := fun a ha => mem_compl.mpr ((mem_boundary G).mp ha).2
  have hcomp : sᶜ.card = 4*k := by rw [card_compl, hV, hs]; omega
  obtain ⟨t, hbt, ht, htcard⟩ := exists_subsuperset_card_eq hsub hb (by omega)
  let u := sᶜ \ t
  have hut : u ⊆ sᶜ := sdiff_subset
  have hu : u.card = 2*k := by
    dsimp [u]
    rw [card_sdiff_of_subset ht, htcard, hcomp]
    omega
  refine ⟨t, u, hs, htcard, hu, disjoint_left.mpr ?_, disjoint_left.mpr ?_,
    disjoint_left.mpr ?_, ?_, ?_⟩
  · intro a ha hat
    exact (mem_compl.mp (ht hat)) ha
  · intro a ha hau
    exact (mem_compl.mp (hut hau)) ha
  · intro a hat hau
    exact (mem_sdiff.mp hau).2 hat
  · ext a
    simp only [mem_union, mem_univ, iff_true, u, mem_sdiff, mem_compl]
    by_cases ha : a ∈ s <;> by_cases hat : a ∈ t <;> simp [ha, hat]
  · intro a ha b hb adj
    exact (mem_sdiff.mp hb).2 (hbt ((mem_boundary G).mpr
      ⟨⟨a, ha, adj⟩, mem_compl.mp (hut hb)⟩))

/-- In order 5k, a connected graph of maximum degree three has a k-set
whose entire external boundary fits in a part of size 2k, for k ≥ 2. -/
lemma subcubic_small_boundary (hG : G.Connected) (deg : ∀ v, G.degree v ≤ 3)
    (k : ℕ) (hk : 2 ≤ k) (hV : Fintype.card V = 5*k) :
    ∃ s : Finset V, s.card = k ∧ (boundary G s).card ≤ 2*k := by
  classical
  have : Nonempty V := hG.nonempty
  let v : V := Classical.choice inferInstance
  have hb : (boundary G {v}).card ≤ 3 := by
    apply (card_le_card (t := G.neighborFinset v) ?_).trans
    · rw [card_neighborFinset_eq_degree]
      exact deg v
    · intro w hw
      obtain ⟨⟨z, hz, adj⟩, _⟩ := (mem_boundary G).mp hw
      rw [mem_singleton.mp hz] at adj
      exact (G.mem_neighborFinset _ _).mpr adj
  have hk' : ({v} : Finset V).card + (k-1) ≤ Fintype.card V := by
    rw [card_singleton, hV]
    omega
  obtain ⟨s, _, hsc, hsb⟩ := grow_boundary G hG 3 (by decide) deg {v} ⟨v, mem_singleton_self v⟩ _ hk'
  rw [card_singleton] at hsc
  refine ⟨s, by omega, ?_⟩
  omega


/-- A nonempty seed with at least two internal neighbors at each vertex
provides a small boundary in a graph of maximum degree four. The seed may
for example be the vertex set of a short cycle. -/
lemma quartic_small_boundary (hG : G.Connected) (deg : ∀ v, G.degree v ≤ 4)
    (k : ℕ) (hV : k ≤ Fintype.card V) (seed : Finset V) (hn : seed.Nonempty)
    (hs : seed.card ≤ k)
    (internal : ∀ v ∈ seed, 2 ≤ (G.neighborFinset v ∩ seed).card) :
    ∃ s : Finset V, s.card = k ∧ (boundary G s).card ≤ 2*k := by
  classical
  have eq : boundary G seed = seed.biUnion (fun v => G.neighborFinset v \ seed) := by
    ext v
    simp [boundary]
    aesop
  have hb : (boundary G seed).card ≤ seed.card * 2 := by
    rw [eq]
    apply card_biUnion_le_card_mul
    intro v hv
    rw [card_sdiff, card_neighborFinset_eq_degree, inter_comm seed]
    have h := internal v hv
    have hdeg := deg v
    omega
  obtain ⟨s, _, he, hb'⟩ := grow_boundary G hG 4 (by decide) deg seed hn (k - seed.card) (by omega)
  simp only [Nat.reduceSub] at hb'
  refine ⟨s, by omega, ?_⟩
  omega

end OMA.BrandtBoundary
#print axioms OMA.BrandtBoundary.grow_boundary
#print axioms OMA.BrandtBoundary.separator_of_boundary
#print axioms OMA.BrandtBoundary.subcubic_small_boundary
#print axioms OMA.BrandtBoundary.quartic_small_boundary
