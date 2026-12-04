import Mathlib

open Finset SimpleGraph

namespace TutteZeroRegion

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def components (A : Finset (Sym2 V)) : ℕ :=
  Nat.card (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent

/-- The rank-generating evaluation of the Tutte polynomial by spanning edge subsets. -/
noncomputable def eval (x y : ℝ) : ℝ :=
  ∑ A ∈ G.edgeFinset.powerset,
    (x - 1) ^ (components A - Nat.card G.ConnectedComponent) *
      (y - 1) ^ (A.card + components A - Fintype.card V)

omit [DecidableEq V] in
private theorem components_empty : components (∅ : Finset (Sym2 V)) = Fintype.card V := by
  unfold components
  rw [Finset.coe_empty, SimpleGraph.fromEdgeSet_empty, ← Nat.card_eq_fintype_card]
  let e : (⊥ : SimpleGraph V).ConnectedComponent ≃ V :=
    ⟨Quot.lift id (fun _ _ hab => SimpleGraph.reachable_bot.mp hab),
      (⊥ : SimpleGraph V).connectedComponentMk,
      fun q => Quot.inductionOn q (fun _ => rfl), fun _ => rfl⟩
  exact Nat.card_congr e

private theorem components_full : components G.edgeFinset = Nat.card G.ConnectedComponent := by
  simp [components, SimpleGraph.fromEdgeSet_edgeSet]

omit [DecidableEq V] in
private theorem components_mono (A : Finset (Sym2 V)) (hA : A ⊆ G.edgeFinset) :
    Nat.card G.ConnectedComponent ≤ components A := by
  apply SimpleGraph.ConnectedComponent.card_le_card_of_le
  calc
    SimpleGraph.fromEdgeSet (A : Set (Sym2 V)) ≤
        SimpleGraph.fromEdgeSet (G.edgeFinset : Set (Sym2 V)) :=
      SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr hA)
    _ = G := by simp [SimpleGraph.fromEdgeSet_edgeSet]

/-- In the closed northeast quadrant, the open sides are also zero-free. -/
theorem pos_of_one_le (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : 1 < x ∨ 1 < y) : 0 < eval G x y := by
  unfold eval
  have hn (A : Finset (Sym2 V)) :
      0 ≤ (x - 1) ^ (components A - Nat.card G.ConnectedComponent) *
        (y - 1) ^ (A.card + components A - Fintype.card V) :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr hx) _) (pow_nonneg (sub_nonneg.mpr hy) _)
  rcases h with hx' | hy'
  · refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun A _ => hn A)
      (Finset.mem_powerset.mpr (Finset.empty_subset _)))
    rw [Finset.card_empty, components_empty, zero_add, Nat.sub_self, pow_zero, mul_one]
    exact pow_pos (sub_pos.mpr hx') _
  · refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun A _ => hn A)
      (Finset.mem_powerset.mpr (Finset.Subset.refl _)))
    rw [components_full, Nat.sub_self, pow_zero, one_mul]
    exact pow_pos (sub_pos.mpr hy') _

omit [DecidableEq V] in
/-- At `(1,2)` the value counts the spanning subgraphs with unchanged component count. -/
theorem eval_one_two :
    eval G 1 2 = ((G.edgeFinset.powerset.filter fun A =>
      components A = Nat.card G.ConnectedComponent).card : ℝ) := by
  unfold eval
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [Nat.cast_one, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro A hA
  have hle := components_mono G A (Finset.mem_powerset.mp hA)
  rw [show (2 : ℝ) - 1 = 1 by norm_num, one_pow, mul_one, sub_self]
  by_cases heq : components A = Nat.card G.ConnectedComponent
  · simp only [heq, Nat.sub_self, pow_zero, if_true]
  · have hs : components A - Nat.card G.ConnectedComponent ≠ 0 := by omega
    simp only [heq, if_false, zero_pow hs]

omit [DecidableEq V] in
private theorem card_components_eq_one_iff [Nonempty V] (H : SimpleGraph V) :
    Nat.card H.ConnectedComponent = 1 ↔ H.Connected := by
  classical
  let := Fintype.ofFinite H.ConnectedComponent
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine { preconnected := ?_, nonempty := inferInstance }
    intro u v
    exact ConnectedComponent.exact ((hc (H.connectedComponentMk u)).trans
      (hc (H.connectedComponentMk v)).symm)
  · intro h
    let := h.preconnected.subsingleton_connectedComponent
    obtain ⟨v⟩ : Nonempty V := inferInstance
    exact ⟨H.connectedComponentMk v, fun _ => Subsingleton.elim _ _⟩

theorem eval_one_two_connected (hG : G.Connected) : by
    classical
    exact eval G 1 2 = ((G.edgeFinset.powerset.filter fun A : Finset (Sym2 V) =>
      (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).Connected).card : ℝ) := by
  classical
  let : Nonempty V := hG.nonempty
  have hcard := (card_components_eq_one_iff G).mpr hG
  rw [eval_one_two, hcard]
  simp only [components, card_components_eq_one_iff]

theorem eval_one_one_pos_of_connected (hG : G.Connected) : 0 < eval G 1 1 := by
  classical
  let : Nonempty V := hG.nonempty
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  have hA : T.edgeFinset ∈ G.edgeFinset.powerset := mem_powerset.mpr (edgeFinset_mono hTG)
  have hGcard := (card_components_eq_one_iff G).mpr hG
  have hTcard := (card_components_eq_one_iff T).mpr hT.connected
  unfold eval
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun A _ => ?_) hA)
  · rw [sub_self, components_full T, hTcard, hGcard, hT.card_edgeFinset]
    simpa only [Nat.sub_self, pow_zero, one_mul] using (zero_lt_one : (0 : ℝ) < 1)
  · positivity

#print axioms eval_one_one_pos_of_connected
#print axioms eval_one_two_connected
#print axioms pos_of_one_le
#print axioms eval_one_two

end TutteZeroRegion
