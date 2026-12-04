import Mathlib

/-!
# OEIS A284516

The digit rule applies to the decimal concatenation of the terms. The OEIS entry
gives a prefix at term 353 where testing only the next term can lead to a dead end.
Lexicographic comparisons below therefore use infinite continuations.

Source: https://oeis.org/A284516
Credit: @saphitv
-/

namespace OMA.S_oeis_a284516

/-- Decimal digits of a positive integer, most significant first. -/
def decimal (x : ℕ) : List ℕ := (Nat.digits 10 x).reverse

/-- The decimal word occurs starting at digit position `k`. -/
def WordAt (digits : ℕ → ℕ) (k : ℕ) (word : List ℕ) : Prop :=
  ∀ i : Fin word.length, digits (k + i.val) = word[i]

/-- A gap of `d` intervening digits is a distance of `d+1` between positions.
The nearest other copy may lie on either side. -/
def LegalDigits (digits : ℕ → ℕ) : Prop :=
  ∀ i, digits i < 10 ∧
    IsLeast {r : ℕ | ∃ j ≠ i, digits j = digits i ∧ Nat.dist i j = r} (digits i + 1)

/-- Intrinsic possibility means that the number's own digits can occur in some
legal surrounding digit stream, independently of the previously chosen terms. -/
def PossibleTerm (x : ℕ) : Prop :=
  0 < x ∧ ∃ digits k, LegalDigits digits ∧ WordAt digits k (decimal x)

/-- Index zero is the first term. Boundaries between terms use the combined
length of all earlier decimal words. -/
def Admissible (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ (∀ n, 0 < a n) ∧ Function.Injective a ∧
    ∃ digits, LegalDigits digits ∧ ∀ n,
      WordAt digits (∑ j ∈ Finset.range n, (decimal (a j)).length) (decimal (a n))

/-- After every shared initial segment the next term is the least that allows
an admissible continuation. -/
def IsEarliest (a : ℕ → ℕ) : Prop :=
  Admissible a ∧ ∀ b, Admissible b → ∀ n, (∀ i < n, a i = b i) → a n ≤ b n

theorem spacing {f : ℕ → ℕ} (h : LegalDigits f) {j k : ℕ} (lt : j<k) (same : f k=f j) :
    j+f j+1 ≤ k := by
  have bound := (h j).2.2 ⟨k,lt.ne',same,rfl⟩
  rw [Nat.dist_eq_sub_of_le lt.le] at bound
  omega

theorem partner {f : ℕ → ℕ} (h : LegalDigits f) (k i d : ℕ) (val : f (k+i)=d)
    (left : d+1 ≤ i) : f (k+(i-(d+1)))=d ∨ f (k+(i+d+1))=d := by
  obtain ⟨j,_,eqn,dist⟩ := (h (k+i)).2.1
  rw [val] at eqn dist
  unfold Nat.dist at dist
  rcases (show j=k+(i-(d+1)) ∨ j=k+(i+d+1) by omega) with rfl | rfl
  · exact Or.inl eqn
  · exact Or.inr eqn

def CanAppend (w : List ℕ) (v : ℕ) : Prop :=
  ∀ i : Fin w.length,
    let d := w[i]
    (d = v → i.val+d+1 ≤ w.length) ∧
      (d+1 ≤ i.val → i.val+d+1 = w.length →
       w[i.val-(d+1)]'(lt_of_le_of_lt (Nat.sub_le ..) i.isLt) = d ∨ v = d)

instance (w : List ℕ) (v : ℕ) : Decidable (CanAppend w v) := by unfold CanAppend; infer_instance

theorem can_append {f : ℕ → ℕ} (h : LegalDigits f) {k w} (occ : WordAt f k w) :
    CanAppend w (f (k+w.length)) := by
  intro i
  dsimp only
  constructor
  · intro eqn
    have val := occ i
    have ne : k+i.val < k+w.length := by omega
    have z := spacing h ne (val.trans eqn).symm
    omega
  · intro left idx
    obtain a | b := partner h k i.val w[i] (occ i) left
    · exact Or.inl ((occ ⟨_,lt_of_le_of_lt (Nat.sub_le ..) i.isLt⟩).symm.trans a)
    · exact Or.inr (by simpa only [idx] using b)

theorem word_append {f : ℕ → ℕ} {k w} (occ : WordAt f k w) :
    WordAt f k (w++[f (k+w.length)]) := by
  intro i
  change f (k+i.val) = (w++[f (k+w.length)])[i.val]
  by_cases ht : i.val < w.length
  · rw [List.getElem_append_left ht]
    exact occ ⟨_,ht⟩
  · have eqn : i.val=w.length := by have := i.isLt; simp at this; omega
    rw [List.getElem_append_right (by omega)]
    simp [eqn]

def canExtend (w : List ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => (List.range 10).any fun d => decide (CanAppend w d) && canExtend (w++[d]) n

theorem hasExtension {f : ℕ → ℕ} (h : LegalDigits f) {k w} (occ : WordAt f k w) (n : ℕ) :
    canExtend w n = true := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    apply List.any_eq_true.mpr
    refine ⟨f (k+w.length),List.mem_range.mpr (h _).1,?_⟩
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (can_append h occ),ih (word_append occ)⟩

def canStartTerm (w : List ℕ) (n : ℕ) : Bool :=
  (List.range 10).any fun d =>
    decide (0<d ∧ CanAppend w d) && canExtend (w++[d]) n

theorem start_test {f : ℕ → ℕ} (h : LegalDigits f) {k w} (occ : WordAt f k w)
    (pos : 0<f (k+w.length)) (n : ℕ) : canStartTerm w n = true := by
  apply List.any_eq_true.mpr
  refine ⟨f (k+w.length),List.mem_range.mpr (h _).1,?_⟩
  exact Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true ⟨pos,can_append h occ⟩,hasExtension h (word_append occ) n⟩

def suffix : List ℕ := [7,1,9,1,6,4,2,3,7,2,4,3,9,1,8,1,7]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem rejected_353 (w : List ℕ) (choice : w=suffix++[4,5,6] ∨ w=suffix++[6,3,5])
    {f : ℕ → ℕ} (h : LegalDigits f) {k} (occ : WordAt f k w) : f (k+w.length)=0 := by
  by_contra! ne
  have fail : canStartTerm w 4 = false := by
    sorry
  have ok := start_test h occ (by omega) 4
  rw [fail] at ok
  contradiction

#print axioms rejected_353

theorem leading_positive {x : ℕ} (pos : 0<x) {f k} (occ : WordAt f k (decimal x)) :
    0<f k := by
  have hn := (Nat.digits_ne_nil_iff_ne_zero (b:=10)).mpr pos.ne'
  have len : 0 < (decimal x).length := by simpa [decimal] using List.length_pos_iff.mpr hn
  have h := occ ⟨0,len⟩
  simp only [Nat.add_zero] at h
  have first := Nat.getLast_digit_ne_zero 10 pos.ne'
  rw [List.getLast_eq_head_reverse] at first
  have head_pos (l : List ℕ) (len : 0<l.length)
      (nz : l.head (List.length_pos_iff.mp len) ≠ 0) :
      0 < l[(⟨0,len⟩ : Fin l.length)] := by
    cases l with
    | nil => simp at len
    | cons d ds => exact Nat.pos_of_ne_zero nz
  rw [h]
  exact head_pos (decimal x) len first

def canWrite (w : List ℕ) : List ℕ → Bool
  | [] => true
  | d::ds => decide (CanAppend w d) && canWrite (w++[d]) ds

theorem write_sound {f : ℕ → ℕ} (h : LegalDigits f) {k w} (old : WordAt f k w)
    (ds : List ℕ) (new : WordAt f (k+w.length) ds) :
    canWrite w ds = true ∧ WordAt f k (w++ds) := by
  induction ds generalizing w with
  | nil => exact ⟨rfl,by simpa using old⟩
  | cons d ds ih =>
    have val : f (k+w.length)=d := by simpa using new ⟨0,by simp⟩
    have append : WordAt f k (w++[d]) := val ▸ word_append old
    have tailPos : WordAt f (k+(w++[d]).length) ds := by
      intro i
      have eqn := new ⟨i.val+1,by simp⟩
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, List.getElem_cons_succ] using eqn
    obtain ⟨ok,rest⟩ := ih append tailPos
    exact ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true (val ▸ can_append h old),ok⟩,by simpa using rest⟩

def lastTwenty : List ℕ := [6,8,1]++suffix

/-- Previously used integers, sorted, from entries 1 through 352 of the OEIS table. -/
def used : List ℕ :=
  [1,2,3,4,5,6,7,8,9,12,13,14,15,16,17,18,19,21,
   23,24,25,26,27,28,29,31,32,34,35,36,37,38,39,41,42,43,
   45,46,47,48,49,51,52,53,54,56,57,58,59,61,62,63,64,65,
   67,68,69,71,72,73,74,75,76,78,79,81,82,83,84,85,86,87,
   89,91,92,93,94,95,96,97,98,100,121,123,124,125,126,127,128,129,
   131,132,134,135,136,137,138,139,141,142,143,145,146,147,148,149,151,152,
   153,156,157,158,159,161,162,163,164,168,171,172,181,191,200,213,214,215,
   216,217,218,219,231,234,235,236,237,238,239,241,243,245,246,247,248,249,
   251,253,254,256,257,258,259,261,263,264,265,268,269,271,273,274,275,276,
   283,285,286,287,293,295,300,312,314,315,316,317,318,319,321,324,325,326,
   327,328,329,342,345,346,347,348,349,351,352,354,356,357,358,361,362,364,
   365,367,369,372,376,381,382,392,395,400,413,415,416,417,418,419,421,423,
   425,426,427,428,429,431,432,435,436,437,438,439,451,453,461,463,469,471,
   472,473,475,482,485,487,493,500,512,513,514,516,517,518,519,521,523,524,
   526,529,531,532,534,536,537,538,539,542,543,561,562,572,584,600,612,613,
   615,617,618,621,624,625,628,631,632,637,641,651,652,653,681,700,712,713,
   714,716,718,719,721,723,726,741,742,748,751,752,754,782,800,812,813,814,
   815,816,817,831,832,846,871,874,900,912,914,918,921,925,931,932,935,941,
   952,961,973,1314,1519,2131,2142,2161,2362,2372,2431,2439,2652,2683,2862,3125,3200,4100,
   4151,4382,4391,5241,5426,6521,7549,8326,8743,21612]

/-- Every unused positive candidate through 999 fails within six more digits
when the next term must begin with a nonzero digit. -/
def survives (x : ℕ) : Bool :=
  !used.contains x && canWrite lastTwenty (decimal x) &&
    canStartTerm (lastTwenty++decimal x) 5

def checkBlock (b : ℕ) : Bool := (List.range 50).all fun i =>
  let x := 50*b+i
  x==0 || !survives x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem checked_blocks (b : Fin 20) : checkBlock b.val = true := by
  sorry

theorem none_small {x : ℕ} (hx : x < 1000) : (x==0 || !survives x) = true := by
  have ok := List.all_eq_true.mp (checked_blocks ⟨x/50,by omega⟩) (x%50)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simpa [Nat.div_add_mod] using ok

theorem lower_353 {f : ℕ → ℕ} (h : LegalDigits f) {k x y} (xpos : 0<x) (ypos : 0<y)
    (unused : x ∉ used) (hist : WordAt f k lastTwenty)
    (next : WordAt f (k+lastTwenty.length) (decimal x))
    (after : WordAt f (k+(lastTwenty++decimal x).length) (decimal y)) : 1000 ≤ x := by
  by_contra! small
  have bound := none_small small
  obtain ⟨ok,cont⟩ := write_sound h hist (decimal x) next
  have alive := start_test h cont (leading_positive ypos after) 5
  simp [survives,unused,xpos.ne',ok,alive] at bound

#print axioms lower_353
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
    lastTwenty <:+ listed.flatMap decimal := by sorry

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
