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

/-- Unordered exact covers using only members of a prescribed block family. -/
def covers (A : Finset (Finset ℕ)) (s : Finset ℕ) : Finset (Finset (Finset ℕ)) :=
  A.powerset.filter fun P => (P : Set (Finset ℕ)).PairwiseDisjoint id ∧ P.biUnion id = s

private theorem mem_covers {A : Finset (Finset ℕ)} {s : Finset ℕ} {P : Finset (Finset ℕ)} :
    P ∈ covers A s ↔ P ⊆ A ∧ (P : Set (Finset ℕ)).PairwiseDisjoint id ∧ P.biUnion id = s := by
  simp [covers]

/-- Each cover chooses exactly one block through the designated point. -/
theorem covers_rec (A : Finset (Finset ℕ)) (s : Finset ℕ) {x : ℕ} (hx : x ∈ s) :
    (covers A s).card = ∑ b ∈ A.filter (fun b => x ∈ b ∧ b ⊆ s), (covers A (s \ b)).card := by
  classical
  let B := A.filter (fun b => x ∈ b ∧ b ⊆ s)
  let R (b : Finset ℕ) := (covers A (s \ b)).image (insert b)
  have bin {b} (hb : b ∈ B) : b ∈ A ∧ x ∈ b ∧ b ⊆ s := mem_filter.mp hb
  have below {b P} (hP : P ∈ covers A (s \ b)) {c} (hc : c ∈ P) : c ⊆ s \ b := by
    rw [← (mem_covers.mp hP).2.2]
    exact fun z hz => mem_biUnion.mpr ⟨c,hc,hz⟩
  have fresh {b P} (hb : b ∈ B) (hP : P ∈ covers A (s \ b)) : b ∉ P := by
    intro hc
    exact (mem_sdiff.mp (below hP hc (bin hb).2.1)).2 (bin hb).2.1
  have split : covers A s = B.biUnion R := by
    ext P
    constructor
    · intro hP
      obtain ⟨hs,hd,he⟩ := mem_covers.mp hP
      obtain ⟨b,hb,hx'⟩ := mem_biUnion.mp (he ▸ hx)
      have bs : b ⊆ s := fun z hz => he ▸ mem_biUnion.mpr ⟨b,hb,hz⟩
      refine mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨hs hb,hx',bs⟩,
        mem_image.mpr ⟨P.erase b,mem_covers.mpr ⟨(erase_subset ..).trans hs,hd.subset (erase_subset ..),?_⟩,
          insert_erase hb⟩⟩
      ext z
      constructor
      · intro hz
        obtain ⟨c,hc,hzc⟩ := mem_biUnion.mp hz
        obtain ⟨hcb,hc⟩ := mem_erase.mp hc
        exact mem_sdiff.mpr ⟨he ▸ mem_biUnion.mpr ⟨c,hc,hzc⟩,disjoint_left.mp (hd hc hb hcb) hzc⟩
      · intro hz
        obtain ⟨hze,hzb⟩ := mem_sdiff.mp hz
        obtain ⟨c,hc,hzc⟩ := mem_biUnion.mp (he ▸ hze)
        exact mem_biUnion.mpr ⟨c,mem_erase.mpr ⟨fun h => hzb (h ▸ hzc),hc⟩,hzc⟩
    · intro hP
      obtain ⟨b,hb,hm⟩ := mem_biUnion.mp hP
      obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hm
      obtain ⟨hs,hd,he⟩ := mem_covers.mp hQ
      refine mem_covers.mpr ⟨insert_subset (bin hb).1 hs, ?_, ?_⟩
      · rw [coe_insert,Set.pairwiseDisjoint_insert]
        exact ⟨hd,fun c hc _ => disjoint_left.mpr (fun _ hz hzc => (mem_sdiff.mp (below hQ hc hzc)).2 hz)⟩
      · rw [biUnion_insert,he]
        change b ∪ (s \ b) = s
        ext z
        simp only [mem_union,mem_sdiff]
        by_cases hz : z ∈ b
        · simp [hz,(bin hb).2.2 hz]
        · simp [hz]
  have uniqueR : (B : Set (Finset ℕ)).PairwiseDisjoint R := by
    intro b hb c hc hbc
    apply disjoint_left.mpr
    intro P hPb hPc
    obtain ⟨Q,hQ,hEQ⟩ := mem_image.mp hPb
    obtain ⟨U,hU,hEU⟩ := mem_image.mp hPc
    have hcP : c ∈ P := hEU ▸ mem_insert_self ..
    rw [← hEQ] at hcP
    have hcQ := (mem_insert.mp hcP).resolve_left (Ne.symm hbc)
    exact (mem_sdiff.mp (below hQ hcQ (bin hc).2.1)).2 (bin hb).2.1
  rw [split,card_biUnion uniqueR]
  apply sum_congr rfl
  intro b hb
  apply card_image_of_injOn
  intro Q hQ U hU he
  have eq := congrArg (fun P : Finset (Finset ℕ) => P.erase b) he
  simpa only [erase_insert (fresh hb hQ),erase_insert (fresh hb hU)] using eq

end APPacking
