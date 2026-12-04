import WordGaps

namespace OMA.S_oeis_a284516
/-- Entries 1 through 352 in their published order. -/
def listed : List ℕ :=
  [1,2,13,24,5,3,6,7,4,8,52,9,62,73,18,131,91,21,
   32,41,31,54,16,12,51,216,14,15,17,42,35,26,37,19,126,82,
   47,529,428,57,23,121,34,25,72,43,65,83,74,96,53,48,235,29,
   36,27,325,86,39,75,300,81,61,92,45,261,415,28,324,63,59,482,
   652,141,93,64,231,2161,38,49,327,421,812,97,200,46,85,243,265,381,
   71,56,191,87,161,312,932,58,67,315,136,871,213,241,316,400,78,264,
   253,748,351,214,215,143,68,531,716,94,800,741,219,217,100,84,236,2431,
   816,79,151,416,754,98,263,245,328,425,69,247,286,435,973,285,234,76,
   314,123,621,317,89,345,637,485,961,413,124,321,512,132,513,127,326,95,
   287,2652,392,831,417,134,283,271,319,181,237,2439,524,721,514,137,543,268,
   249,256,418,152,912,135,273,295,238,713,125,628,475,364,931,712,142,395,
   431,615,138,463,254,218,153,171,318,129,723,426,354,900,651,714,156,347,
   832,612,139,813,157,342,952,471,613,145,361,4151,239,2131,246,259,437,653,
   248,276,419,128,624,500,941,516,172,352,632,751,814,159,641,815,163,925,
   3200,251,617,148,562,472,518,146,357,432,6521,718,149,367,438,526,921,517,
   162,542,376,439,258,274,1519,487,356,1314,536,742,382,537,469,584,2362,539,
   423,5241,618,147,365,4382,752,346,935,427,625,493,874,362,532,846,523,429,
   358,436,7549,2862,700,349,538,473,561,918,726,521,3125,329,461,2142,369,534,
   782,5426,372,8326,451,914,158,600,293,2683,257,269,453,8743,519,168,275,21612,
   572,348,631,4100,681,719,164,2372,4391,817]

theorem table_facts : listed.length=352 ∧ listed.toFinset=used.toFinset ∧
    lastTwenty <:+ listed.flatMap decimal := by decide +kernel

def past (a : ℕ → ℕ) (n : ℕ) := ((List.range n).map a).flatMap decimal

theorem past_len (a : ℕ → ℕ) (n : ℕ) :
    (past a n).length = ∑ j ∈ Finset.range n, (decimal (a j)).length := by
  induction n with
  | zero => simp [past]
  | succ n ih =>
    have step : past a (n+1) = past a n ++ decimal (a n) := by simp [past,List.range_succ]
    rw [step,List.length_append,ih,Finset.sum_range_succ]

theorem complete_prefix_lower (a : ℕ → ℕ) (ad : Admissible a)
    (first : (List.range 352).map a = listed) : 1000 ≤ a 352 := by
  obtain ⟨_,pos,inj,f,h,words⟩ := ad
  have atPos (n : ℕ) : WordAt f (past a n).length (decimal (a n)) := past_len a n ▸ words n
  have wp (n : ℕ) : WordAt f 0 (past a n) := by
    induction n with
    | zero => intro i; exact Fin.elim0 i
    | succ n ih =>
      have nw : WordAt f (0+(past a n).length) (decimal (a n)) := by simpa using atPos n
      simpa [past,List.range_succ] using (write_sound h ih _ nw).2
  have unused : a 352 ∉ used := by
    intro mem
    have x : a 352 ∈ listed := by
      apply List.mem_toFinset.mp
      rw [table_facts.2.1]
      exact List.mem_toFinset.mpr mem
    rw [← first] at x
    obtain ⟨i,hi,eqn⟩ := List.mem_map.mp x
    exact (List.mem_range.mp hi).ne (inj eqn)
  obtain ⟨front,hs⟩ := table_facts.2.2
  have ep : past a 352 = front++lastTwenty := by
    unfold past
    rw [first,hs]
  have prev := wp 352
  rw [ep] at prev
  have suffixAt : WordAt f front.length lastTwenty := by
    intro i
    have idx : front.length+i.val < (front++lastTwenty).length := by simp
    have vv := prev ⟨_,idx⟩
    change f (0+(front.length+i.val)) = (front++lastTwenty)[front.length+i.val] at vv
    rw [Nat.zero_add,List.getElem_append_right (by omega)] at vv
    change f (front.length+i.val)=lastTwenty[i.val]
    simpa only [Nat.add_sub_cancel_left] using vv
  apply lower_353 h (pos 352) (pos 353) unused suffixAt
  · simpa only [ep,List.length_append] using atPos 352
  · have step (n : ℕ) : past a (n+1) = past a n ++ decimal (a n) := by simp [past,List.range_succ]
    have nextEq : past a 353 = _ := step 352
    simpa only [nextEq,ep,List.length_append,Nat.add_assoc] using atPos 353

#print axioms complete_prefix_lower

end OMA.S_oeis_a284516
