import Mathlib
namespace APPacking
open Finset

def ap (a d t : ℕ) : Finset ℕ := (range t).image (fun j => a+j*d)

def IsBlock (t : ℕ) (b : Finset ℕ) : Prop :=
  ∃ a d l : ℕ, 0 < d ∧ t ≤ l ∧ b = ap a d l

def Valid (n t : ℕ) (P : Finset (Finset ℕ)) : Prop :=
  (P : Set (Finset ℕ)).PairwiseDisjoint id ∧ P.biUnion id = range n ∧ ∀ b ∈ P, IsBlock t b

noncomputable def partitions (n t : ℕ) : Finset (Finset (Finset ℕ)) := by
  classical
  exact ((range n).powerset.powerset).filter (Valid n t)

theorem mem_partitions {n t : ℕ} {P : Finset (Finset ℕ)} :
    P ∈ partitions n t ↔ Valid n t P := by
  classical
  constructor
  · exact fun h => (mem_filter.mp h).2
  · intro h
    refine mem_filter.mpr ⟨mem_powerset.mpr (fun b hb => mem_powerset.mpr ?_),h⟩
    intro x hx
    rw [← h.2.1]
    exact mem_biUnion.mpr ⟨b,hb,hx⟩

theorem partitions_upper {n t : ℕ} (ht : 0 < t) : (partitions n t).card ≤ n ^ n := by
  classical
  let Part := {P // P ∈ partitions n t}
  have valid (P : Part) : Valid n t P.val := mem_partitions.mp P.property
  have inside (P : Part) {b : Finset ℕ} (hb : b ∈ P.val) {x : ℕ} (hx : x ∈ b) :
      x < n := by
    apply mem_range.mp
    rw [← (valid P).2.1]
    exact mem_biUnion.mpr ⟨b, hb, hx⟩
  have common (P : Part) {a b : Finset ℕ} (ha : a ∈ P.val) (hb : b ∈ P.val)
      {x : ℕ} (hxa : x ∈ a) (hxb : x ∈ b) : a = b := by
    by_contra hne
    exact Finset.disjoint_left.mp ((valid P).1 ha hb hne) hxa hxb
  have covered (P : Part) (x : Fin n) : ∃ b ∈ P.val, x.val ∈ b := by
    have hx : x.val ∈ range n := mem_range.mpr x.isLt
    rw [← (valid P).2.1] at hx
    exact mem_biUnion.mp hx
  let block (P : Part) (x : Fin n) := (covered P x).choose
  have spec (P : Part) (x : Fin n) : block P x ∈ P.val ∧ x.val ∈ block P x :=
    (covered P x).choose_spec
  let rep (b : Finset ℕ) := if h : b.Nonempty then b.min' h else 0
  have rep_mem (P : Part) (x : Fin n) : rep (block P x) ∈ block P x := by
    have hn : (block P x).Nonempty := ⟨x.val, (spec P x).2⟩
    simpa [rep, hn] using (block P x).min'_mem hn
  let encode (P : Part) (x : Fin n) : Fin n :=
    ⟨rep (block P x), inside P (spec P x).1 (rep_mem P x)⟩
  have encode_iff (P : Part) (x y : Fin n) :
      encode P x = encode P y ↔ block P x = block P y := by
    constructor
    · intro h
      have hy : rep (block P x) ∈ block P y := by
        change (encode P x).val ∈ block P y
        rw [h]
        exact rep_mem P y
      exact common P (spec P x).1 (spec P y).1 (rep_mem P x) hy
    · intro h
      exact Fin.ext (congrArg rep h)
  let fiber (f : Fin n → Fin n) (x : Fin n) :=
    ((univ : Finset (Fin n)).filter (fun y => f y = f x)).image Fin.val
  have fiber_eq (P : Part) (x : Fin n) : fiber (encode P) x = block P x := by
    ext k
    constructor
    · intro hk
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hk
      rw [← (encode_iff P y x).mp (mem_filter.mp hy).2]
      exact (spec P y).2
    · intro hk
      let y : Fin n := ⟨k, inside P (spec P x).1 hk⟩
      have heq := common P (spec P y).1 (spec P x).1 (spec P y).2 hk
      exact mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, (encode_iff P y x).mpr heq⟩, rfl⟩
  have decode (P : Part) : univ.image (fiber (encode P)) = P.val := by
    ext b
    constructor
    · intro hb
      obtain ⟨x, _, rfl⟩ := mem_image.mp hb
      rw [fiber_eq]
      exact (spec P x).1
    · intro hb
      obtain ⟨a, d, l, _, hl, h⟩ := (valid P).2.2 b hb
      have ha : a ∈ b := by
        rw [h]
        exact mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp⟩
      let x : Fin n := ⟨a, inside P hb ha⟩
      exact mem_image.mpr ⟨x, mem_univ _, (fiber_eq P x).trans
        (common P (spec P x).1 hb (spec P x).2 ha)⟩
  have inj : Function.Injective encode := by
    intro P Q h
    apply Subtype.ext
    rw [← decode P, ← decode Q, h]
  simpa [Part] using Fintype.card_le_of_injective encode inj

end APPacking
