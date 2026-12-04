import PrimeComplement32

/-! An exact finite benchmark for the second block of Erdős 32. -/
open Finset PrimeComplement32
open scoped Classical

namespace SmallPrimeCover32

def hits (a n : ℕ) := Nat.testBit 3622934801701902697686555901643181168549895964810913375391936802953324275884 (n-a)

lemma hits_spec : ∀ m : Fin 256, Nat.testBit 3622934801701902697686555901643181168549895964810913375391936802953324275884 m.val = true ↔ m.val.Prime := by
  decide +kernel

def search : ℕ → List ℕ → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | k+1, n :: ns => (List.range (n+1)).any fun a =>
    (4 ≤ a && a % 2 == 1 && hits a n) &&
      search k (ns.filter fun m => !(hits a m))

lemma complete (k : ℕ) (xs : List ℕ) (B : Finset ℕ) (hk : B.card ≤ k)
    (hb : ∀ a ∈ B, 4 ≤ a ∧ Odd a)
    (hx : ∀ n ∈ xs, ∃ a ∈ B, a ≤ n ∧ hits a n = true) :
    search k xs = true := by
  induction k generalizing xs B with
  | zero =>
    have hB := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    cases xs with
    | nil => rfl
    | cons n ns =>
      obtain ⟨a,ha,_⟩ := hx n (by simp)
      simp [hB] at ha
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons n ns =>
      obtain ⟨a,ha,han,hit⟩ := hx n (by simp)
      apply List.any_eq_true.mpr
      refine ⟨a, List.mem_range.mpr (by omega), ?_⟩
      have ho := Nat.odd_iff.mp (hb a ha).2
      simp only [decide_eq_true (hb a ha).1, ho, beq_self_eq_true, hit, Bool.true_and]
      apply ih _ (B.erase a)
      · rw [card_erase_of_mem ha]; omega
      · exact fun b hh => hb b (mem_erase.mp hh).2
      · intro m hm
        obtain ⟨hns, hnothit⟩ := List.mem_filter.mp hm
        obtain ⟨b, hB, hbm, hhit⟩ := hx m (List.mem_cons_of_mem n hns)
        refine ⟨b, mem_erase.mpr ⟨?_, hB⟩, hbm, hhit⟩
        rintro rfl
        simp [hhit] at hnothit

def tests := List.range' 16 76 2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1200000 in
lemma no_four : search 4 tests = false := by decide +kernel

def witness : Finset ℕ := {5,9,13,87,91}

lemma five_cover : ∀ n : Fin 256, 16 ≤ n.val → Even n.val →
    ∃ a ∈ witness, (n.val - a).Prime := by decide +kernel


def evens := (Ico 16 256).filter Even

lemma minimum_cost (B : Finset ℕ) (hB : ∀ a ∈ B, 4 ≤ a) :
    5 ≤ B.card + (evens.filter (fun n => ¬ covered B n)).card := by
  have hS n (hn : n ∈ evens) : 4+3 ≤ n ∧ Even n := by
    obtain ⟨hi, h2⟩ := mem_filter.mp hn
    exact ⟨(by decide : 4+3 ≤ 16).trans (mem_Ico.mp hi).1, h2⟩
  obtain ⟨C, hodd, hsize, hcov⟩ := repair_even 4 B evens hB hS
  apply le_of_not_gt
  intro h
  have hsearch := complete 4 tests C (by omega) hodd (by
    intro n hn
    obtain ⟨i, hi, hEq⟩ := List.mem_range'.mp hn
    have hl : 16 ≤ n := by omega
    have hu : n < 256 := by omega
    have hev : Even n := Nat.even_iff.mpr (by omega)
    obtain ⟨p, hp, a, ha, hpa⟩ := hcov n (mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,hu⟩,hev⟩)
    refine ⟨a, ha, by omega, (hits_spec ⟨n-a, by omega⟩).2 ?_⟩
    show (n-a).Prime
    simpa [hpa] using hp)
  exact Bool.noConfusion (no_four.symm.trans hsearch)

lemma optimal_witness : witness.card = 5 ∧ (∀ a ∈ witness, 4 ≤ a) ∧
    ∀ n ∈ evens, covered witness n := by
  refine ⟨by decide, by decide, ?_⟩
  intro n hn
  obtain ⟨hi, h2⟩ := mem_filter.mp hn
  obtain ⟨hlo, hup⟩ := mem_Ico.mp hi
  obtain ⟨a, ha, hp⟩ := five_cover ⟨n,hup⟩ hlo h2
  change (n-a).Prime at hp
  have hpos := hp.pos
  exact ⟨n-a, hp, a, ha, by omega⟩

#print axioms minimum_cost
#print axioms optimal_witness
end SmallPrimeCover32
