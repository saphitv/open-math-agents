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

private theorem chunk_below {s t : ℕ} {P : Finset (Finset ℕ)} (h : Valid s t P)
    {b x} (hb : b ∈ P) (hx : x ∈ b) : x < s := by
  apply mem_range.mp
  rw [← h.2.1]
  exact mem_biUnion.mpr ⟨b, hb, hx⟩

private theorem chunk_append {s n t : ℕ} {P : Finset (Finset ℕ)} (h : Valid s t P)
    (hn : s + t ≤ n) : Valid n t (insert (Ico s n) P) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [coe_insert]
    apply h.1.insert
    intro b hb _
    apply disjoint_left.mpr
    intro x hx hxb
    exact (not_lt_of_ge (mem_Ico.mp hx).1) (chunk_below h hb hxb)
  · rw [biUnion_insert, h.2.1]
    ext x
    simp only [id_eq, mem_union, mem_Ico, mem_range]
    omega
  · intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · refine ⟨s, 1, n-s, by decide, by omega, ?_⟩
      ext x
      simp only [mem_Ico, ap, mem_image, mem_range, Nat.mul_one]
      constructor
      · intro hx
        exact ⟨x-s, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩
        omega
    · exact h.2.2 b hb

private theorem chunk_cancel {s n t : ℕ} {P Q : Finset (Finset ℕ)} (hP : Valid s t P)
    (hQ : Valid s t Q) (hs : s < n) (heq : insert (Ico s n) P = insert (Ico s n) Q) :
    P = Q := by
  have fresh {R : Finset (Finset ℕ)} (h : Valid s t R) : Ico s n ∉ R :=
    fun hb => (lt_irrefl s) (chunk_below h hb (left_mem_Ico.mpr hs))
  simpa only [erase_insert (fresh hP), erase_insert (fresh hQ)] using
    congrArg (fun R : Finset (Finset ℕ) => R.erase (Ico s n)) heq

theorem chunk_step {s t : ℕ} (ht : 0 < t) :
    (partitions s t).card * (t+1) ≤ (partitions (s+3*t) t).card := by
  classical
  let split (p : Finset (Finset ℕ) × ℕ) :=
    insert (Ico (s+t+p.2) (s+3*t)) (insert (Ico s (s+t+p.2)) p.1)
  let options := partitions s t ×ˢ range (t+1)
  have maps {P : Finset (Finset ℕ)} {d : ℕ} (hP : Valid s t P) (hd : d ≤ t) :
      Valid (s+3*t) t (split (P,d)) :=
    chunk_append (chunk_append hP (by dsimp; omega)) (by dsimp; omega)
  have hinj : Set.InjOn split options := by
    rintro ⟨P,d⟩ hPd ⟨Q,e⟩ hQe heq
    obtain ⟨hP, hd⟩ := mem_product.mp hPd
    obtain ⟨hQ, he⟩ := mem_product.mp hQe
    have hp := mem_partitions.mp hP
    have hq := mem_partitions.mp hQ
    have hd' := mem_range.mp hd
    have he' := mem_range.mp he
    have hfirst : Ico s (s+t+d) = Ico s (s+t+e) := by
      have hleft : Ico s (s+t+d) ∈ split (P,d) := by simp [split]
      rw [heq] at hleft
      have hright : Ico s (s+t+e) ∈ split (Q,e) := by simp [split]
      by_contra hne
      have hdis := (maps hq (by omega : e ≤ t)).1 hleft hright hne
      exact disjoint_left.mp hdis (left_mem_Ico.mpr (by omega))
        (left_mem_Ico.mpr (by omega))
    have hde : d = e := by
      have hh := congrArg Finset.card hfirst
      simp only [Nat.card_Ico] at hh
      omega
    subst e
    refine Prod.ext ?_ rfl
    exact chunk_cancel hp hq (by omega : s < s+t+d)
      (chunk_cancel (chunk_append hp (by omega : s+t ≤ s+t+d))
        (chunk_append hq (by omega : s+t ≤ s+t+d)) (by omega : s+t+d < s+3*t) heq)
  have hcard : options.card ≤ (partitions (s+3*t) t).card := by
    apply card_le_card_of_injOn split _ hinj
    rintro ⟨P,d⟩ h
    obtain ⟨hP, hd⟩ := mem_product.mp h
    apply mem_partitions.mpr
    exact maps (mem_partitions.mp hP) (Nat.le_of_lt_succ (mem_range.mp hd))
  simpa only [options, card_product, card_range] using hcard

theorem chunk_lower {t : ℕ} (ht : 0 < t) (k : ℕ) :
    (t+1)^k ≤ (partitions (3*t*k) t).card := by
  induction k with
  | zero =>
    have hv : Valid 0 t ∅ := by simp [Valid]
    have hc : 0 < (partitions 0 t).card := card_pos.mpr ⟨∅, mem_partitions.mpr hv⟩
    rw [pow_zero, Nat.mul_zero]
    omega
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    exact (Nat.mul_le_mul_right (t+1) ih).trans (chunk_step ht)

end APPacking
