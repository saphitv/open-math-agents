import OMAStatements.S_mo_315477
import Mathlib

/-!
# A column encoding for induced even-degree subgraphs of a grid

Source: https://mathoverflow.net/questions/315477.
The grid definitions come from project statement PR 124748. Its parameters
m and n denote a rectangle with r = m + 2 rows and c = n + 2 columns.

Read each column from top to bottom. Mark an occupied square when the square
above it is unmarked, treating the top boundary as unmarked. A marker pattern
determines its input row by row. Below an unmarked square the next mark tells
us occupancy directly. Below a marked square the even degree of that occupied
square determines its last unseen neighbor. This works for disconnected
subgraphs and isolated vertices as well.

Each column gives a length-r word with no consecutive marks. These words
number F(r+2), so fib_bound_all bounds the total over all sizes by F(r+2)^c.
For k occupied squares there are between ceil(k/2) and k marks. There are
choose(r+1-j,j) column words with j marks. Thus weight_vector_bound can be
evaluated by summing the coefficients of degrees ceil(k/2) through k in

  (sum over j of choose(r+1-j,j) * z^j)^c.

For example, on a four-by-four grid the base polynomial is 1+4z+3z^2.
For k=8 the indicated coefficients of its fourth power sum to 3571. These
bounds count possible encodings and need not give the exact graph count.
-/
namespace GridCode
open OMA.S_mo_315477 Finset
open scoped Classical

def mark {α : Type*} (x : ℕ → α → Bool) : ℕ → α → Bool
  | 0, c => x 0 c
  | i+1, c => x (i+1) c && !(mark x i c)

theorem mark_implies {α : Type*} {x : ℕ → α → Bool} {i : ℕ} {c : α}
    (h : mark x i c = true) : x i c = true := by
  cases i with
  | zero => exact h
  | succ i => exact (Bool.and_eq_true_iff.mp h).1

theorem no_adjacent {α : Type*} (x : ℕ → α → Bool) (i : ℕ) (c : α)
    (h : mark x i c = true) : mark x (i+1) c = false := by
  simp [mark, h]

theorem mark_covers {α : Type*} {x : ℕ → α → Bool} {i : ℕ} {c : α}
    (h : x i c = true) :
    mark x i c = true ∨ ∃ j, j+1 = i ∧ mark x j c = true := by
  cases i with
  | zero => exact Or.inl h
  | succ i =>
    cases hm : mark x i c with
    | false => exact Or.inl (by simp [mark, h, hm])
    | true => exact Or.inr ⟨i, rfl, hm⟩

theorem recover {α : Type*} {m : ℕ} {x y : ℕ → α → Bool}
    (he : ∀ i < m, mark x i = mark y i)
    (hforced : ∀ i, i+1 < m → (∀ j ≤ i, x j = y j) →
      ∀ c, x i c = true → x (i+1) c = y (i+1) c) :
    ∀ i < m, x i = y i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases i with
    | zero => exact he 0 hi
    | succ i =>
      funext c
      cases hm : mark x i c with
      | true =>
        exact hforced i hi (fun j hj => ih j (by omega) (by omega)) c (mark_implies hm)
      | false =>
        have hn : mark y i c = false := (congrFun (he i (by omega)) c).symm.trans hm
        have heq := congrFun (he (i+1) hi) c
        simpa [mark, hm, hn] using heq

def cells {α : Type*} [Fintype α] (m : ℕ) (x : ℕ → α → Bool) :
    Finset (Fin m × α) :=
  Finset.univ.filter fun p => x p.1.val p.2 = true

@[simp] theorem mem_cells {α : Type*} [Fintype α] {m : ℕ} {x : ℕ → α → Bool}
    {p : Fin m × α} : p ∈ cells m x ↔ x p.1.val p.2 = true := by
  simp [cells]

theorem marker_bounds {α : Type*} [Fintype α] (m : ℕ) (x : ℕ → α → Bool) :
    ((cells m x).card + 1) / 2 ≤ (cells m (mark x)).card ∧
      (cells m (mark x)).card ≤ (cells m x).card := by
  classical
  let below (p : Fin m × α) : Fin m × α :=
    if h : p.1.val + 1 < m then (⟨p.1.val + 1, h⟩, p.2) else p
  have cover : cells m x ⊆ cells m (mark x) ∪ (cells m (mark x)).image below := by
    intro p hp
    obtain hm | ⟨j, hj, hm⟩ := mark_covers (mem_cells.mp hp)
    · exact Finset.mem_union_left _ (mem_cells.mpr hm)
    · have hnext : j+1 < m := by rw [hj]; exact p.1.isLt
      let prev : Fin m × α := (⟨j, by omega⟩, p.2)
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨prev, mem_cells.mpr hm, ?_⟩
      simp only [below, prev, dif_pos hnext]
      exact Prod.ext (Fin.ext hj) rfl
  have hsize := calc
    (cells m x).card ≤ (cells m (mark x) ∪ (cells m (mark x)).image below).card :=
      Finset.card_le_card cover
    _ ≤ (cells m (mark x)).card + ((cells m (mark x)).image below).card :=
      Finset.card_union_le _ _
    _ ≤ (cells m (mark x)).card + (cells m (mark x)).card :=
      Nat.add_le_add_left Finset.card_image_le _
  exact ⟨by omega, Finset.card_le_card fun _ hp => mem_cells.mpr (mark_implies (mem_cells.mp hp))⟩



open Finset

/-- Boolean words in which consecutive positions cannot both be true. -/
def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | 1 => {[false], [true]}
  | n + 2 => (words (n + 1)).image (false :: ·) ∪
      (words n).image (fun l => true :: false :: l)

private theorem prefix_disjoint (s t : Finset (List Bool)) :
    Disjoint (s.image (false :: ·)) (t.image (fun l => true :: false :: l)) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, _, h⟩ := Finset.mem_image.mp hx'
  cases h

private theorem card_prefix (s t : Finset (List Bool)) :
    (s.image (false :: ·) ∪ t.image (fun l => true :: false :: l)).card = s.card + t.card := by
  rw [Finset.card_union_of_disjoint (prefix_disjoint s t)]
  rw [Finset.card_image_of_injective, Finset.card_image_of_injective] <;>
    intro a b h <;> simpa using h

theorem words_card (m : ℕ) : (words m).card = Nat.fib (m + 2) := by
  induction m using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih₀ ih₁ =>
    rw [words, card_prefix, ih₀, ih₁, Nat.fib_add_two (n := n + 2), Nat.add_comm]

private theorem map_range_succ (b : ℕ → Bool) (n : ℕ) :
    (List.range (n + 1)).map b = b 0 :: (List.range n).map (fun i => b (i + 1)) := by
  rw [List.range_succ_eq_map]
  simp [List.map_map, Function.comp_def]

theorem word_mem {b : ℕ → Bool} {m : ℕ}
    (h : ∀ i, i + 1 < m → b i = true → b (i + 1) = false) :
    (List.range m).map b ∈ words m := by
  induction m using Nat.twoStepInduction generalizing b with
  | zero => simp [words]
  | one => cases h₀ : b 0 <;> simp [words, h₀]
  | more n ih₀ ih₁ =>
    rw [map_range_succ, words, Finset.mem_union]
    cases h₀ : b 0 with
    | false =>
      left
      apply Finset.mem_image_of_mem
      apply ih₁
      intro i hi
      exact h (i + 1) (by omega)
    | true =>
      right
      have h₁ : b 1 = false := h 0 (by omega) h₀
      rw [map_range_succ]
      simp only [Nat.zero_add, h₁]
      apply Finset.mem_image_of_mem
      apply ih₀
      intro i hi
      exact h (i + 2) (by omega)

/-- A length-`m` word with `j` true entries is determined by choosing
`j` positions out of `m + 1 - j` after deleting the required gaps. -/
theorem words_weight_card (m j : ℕ) :
    ((words m).filter (fun l => l.count true = j)).card = (m + 1 - j).choose j := by
  induction m using Nat.twoStepInduction generalizing j with
  | zero =>
    cases j with
    | zero => decide
    | succ j =>
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp [words]
  | one =>
    cases j with
    | zero => decide
    | succ j =>
      cases j with
      | zero => decide
      | succ j =>
        rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp [words]
  | more n ih₀ ih₁ =>
    rw [words, Finset.filter_union, Finset.filter_image, Finset.filter_image, card_prefix]
    cases j with
    | zero => simp [ih₁]
    | succ j =>
      simp only [List.count_cons_of_ne Bool.false_ne_true, List.count_cons_self,
        Nat.succ.injEq, ih₀, ih₁]
      by_cases hj : j ≤ n + 1
      · have htop : n + 2 + 1 - (j + 1) = (n + 1 - j) + 1 := by omega
        have hbot : n + 1 + 1 - (j + 1) = n + 1 - j := by omega
        rw [htop, hbot, Nat.choose_succ_succ', Nat.add_comm]
      · rw [Nat.choose_eq_zero_of_lt (n := n + 1 + 1 - (j + 1)) (by omega),
            Nat.choose_eq_zero_of_lt (n := n + 1 - j) (by omega),
            Nat.choose_eq_zero_of_lt (n := n + 2 + 1 - (j + 1)) (by omega)]



def row {m n : ℕ} (s : Finset (Grid m n)) (i : ℕ) (c : Fin (n + 2)) : Bool :=
  if hi : i < m + 2 then decide ((⟨i, hi⟩, c) ∈ s) else false

open scoped Classical in
theorem row_forced {m n : ℕ} {s t : Finset (Grid m n)}
    (hs : ∀ x ∈ s, Even (s.filter (Adjacent x)).card)
    (ht : ∀ x ∈ t, Even (t.filter (Adjacent x)).card)
    (i : ℕ) (c : Fin (n + 2)) (hi : i + 1 < m + 2)
    (hrows : ∀ j ≤ i, row s j = row t j) (hc : row s i c = true) :
    row s (i + 1) c = row t (i + 1) c := by
  classical
  have hi' : i < m + 2 := by omega
  let x : Grid m n := (⟨i, hi'⟩, c)
  let z : Grid m n := (⟨i + 1, hi⟩, c)
  have hprev (y : Grid m n) (hy : y.1.val ≤ i) : y ∈ s ↔ y ∈ t := by
    have h : (row s y.1.val y.2 = true) ↔ (row t y.1.val y.2 = true) := by
      rw [hrows _ hy]
    simpa [row, y.1.isLt] using h
  have hxs : x ∈ s := by simpa [row, hi', x] using hc
  have hxt : x ∈ t := (hprev x le_rfl).mp hxs
  have hxz : Adjacent x z := Or.inr ⟨rfl, Or.inl rfl⟩
  let A := s.filter (Adjacent x)
  let B := t.filter (Adjacent x)
  have herase : A.erase z = B.erase z := by
    ext y
    by_cases hyz : y = z
    · simp [hyz]
    by_cases hxy : Adjacent x y
    · have hle : y.1.val ≤ i := by
        rcases hxy with ⟨h, _⟩ | ⟨h₂, h₁ | h₁⟩
        · exact le_of_eq (congrArg Fin.val h).symm
        · exact (hyz (Prod.ext (Fin.ext h₁.symm) h₂.symm)).elim
        · change y.1.val + 1 = i at h₁
          omega
      simp [A, B, hyz, hxy, hprev y hle]
    · simp [A, B, hyz, hxy]
  have force (U V : Finset (Grid m n)) (he : U.erase z = V.erase z)
      (eu : Even U.card) (ev : Even V.card) : z ∈ U → z ∈ V := by
    intro hu
    by_contra hv
    have hcard := Finset.card_erase_add_one hu
    rw [he, Finset.erase_eq_of_notMem hv] at hcard
    obtain ⟨a, ha⟩ := eu
    obtain ⟨b, hb⟩ := ev
    omega
  have hz : z ∈ s ↔ z ∈ t := by
    have hab : z ∈ A ↔ z ∈ B :=
      ⟨force A B herase (hs x hxs) (ht x hxt), force B A herase.symm (ht x hxt) (hs x hxs)⟩
    simpa [A, B, hxz] using hab
  simp only [row, dif_pos hi]
  change decide (z ∈ s) = decide (z ∈ t)
  simp [hz]


noncomputable def EvenGrid {m n : ℕ} (s : Finset (Grid m n)) := ∀ x ∈ s, Even (s.filter (Adjacent x)).card

private theorem valid_of_mem {m n k : ℕ} {s : Finset (Grid m n)} (h : s ∈ evenSubsets m n k) :
    s.card = k ∧ EvenGrid s := by
  classical
  have hr := mem_filter.mp h
  exact ⟨(mem_powersetCard.mp hr.1).2,hr.2⟩

/-- The nonadjacent marker word in a single column. -/
noncomputable def wordOf {m n : ℕ} (s : Finset (Grid m n)) (c : Fin (n+2)) :
    {l // l ∈ words (m+2)} :=
  ⟨(List.range (m+2)).map (fun i => mark (row s) i c),
    word_mem (fun i _ hi => no_adjacent (row s) i c hi)⟩

private theorem rows_ext {m n : ℕ} {s t : Finset (Grid m n)}
    (he : ∀ i < m+2, row s i = row t i) : s = t := by
  ext ⟨i,c⟩
  have h := congrFun (he i.val i.isLt) c
  simpa [row, i.isLt] using congrArg (fun v : Bool => v = true) h

private theorem encoding_injective {m n : ℕ} {s t : Finset (Grid m n)} (hs : EvenGrid s) (ht : EvenGrid t)
    (he : wordOf s = wordOf t) : s = t := by
  apply rows_ext
  apply recover
  · intro i hi
    funext c
    have h := congrArg Subtype.val (congrFun he c)
    have eqnth := congrArg (fun l : List Bool => l[i]?) h
    simpa [wordOf, List.getElem?_eq_getElem, hi] using eqnth
  · intro i hi h c hx
    exact row_forced hs ht i c hi h hx

/-- A uniform upper bound that enforces parity throughout the grid. -/
theorem fib_bound (m n k : ℕ) :
    (evenSubsets m n k).card ≤ (Nat.fib (m+4))^(n+2) := by
  classical
  let encode (s : {s // s ∈ evenSubsets m n k}) := wordOf s.val
  have inj : Function.Injective encode := by
    intro s t h
    exact Subtype.ext (encoding_injective (valid_of_mem s.property).2 (valid_of_mem t.property).2 h)
  simpa [encode, Fintype.card_fun, words_card, Nat.add_assoc] using Fintype.card_le_of_injective encode inj

/-- The same uniform bound counts all sizes together, by injectivity across sizes. -/
theorem fib_bound_all (m n : ℕ) :
    ((univ : Finset (Grid m n)).powerset.filter (fun s => ∀ x ∈ s, Even (s.filter (Adjacent x)).card)).card
       ≤ (Nat.fib (m+4))^(n+2) := by
  classical
  let A := (univ : Finset (Grid m n)).powerset.filter (fun s => ∀ x ∈ s, Even (s.filter (Adjacent x)).card)
  let enc (s : A) := wordOf s.val
  have inj : Function.Injective enc := by
    intro s t h
    exact Subtype.ext (encoding_injective (mem_filter.mp s.property).2 (mem_filter.mp t.property).2 h)
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, words_card, Nat.add_assoc] using Fintype.card_le_of_injective enc inj

theorem cells_card_eq_sum {α : Type*} [Fintype α] (r : ℕ) (v : ℕ → α → Bool) :
    (cells r v).card = ∑ c : α, ((List.range r).map (fun i => v i c)).count true := by
  classical
  rw [cells, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro c _
  change (∑ i : Fin r, if v i.val c = true then 1 else 0) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => if v i c = true then 1 else 0)]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.count_append, ih]
    cases h : v r c <;> simp [h]

theorem length_of_mem_words {r : ℕ} {l : List Bool} (h : l ∈ words r) : l.length = r := by
  induction r using Nat.twoStepInduction generalizing l with
  | zero =>
    simp only [words, Finset.mem_singleton] at h
    simp [h]
  | one =>
    simp only [words, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> rfl
  | more n ih₀ ih₁ =>
    rw [words, Finset.mem_union] at h
    rcases h with h | h
    · obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp h
      simp [ih₁ hl']
    · obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp h
      simp [ih₀ hl']

/-- Column families whose total number of true entries is between the two bounds. -/
def boundedWords (r c k : ℕ) : Finset (Fin c → List Bool) :=
  (Fintype.piFinset fun _ : Fin c => words r).filter fun w =>
    (k + 1) / 2 ≤ (∑ j, (w j).count true) ∧ (∑ j, (w j).count true) ≤ k

@[simp] theorem mem_boundedWords {r c k : ℕ} {w : Fin c → List Bool} :
    w ∈ boundedWords r c k ↔ (∀ j, w j ∈ words r) ∧
        (k + 1) / 2 ≤ (∑ j, (w j).count true) ∧ (∑ j, (w j).count true) ≤ k := by
  simp [boundedWords]

theorem boundedWords_card (r c k : ℕ) :
    (boundedWords r c k).card =
      ∑ v ∈ (Finset.univ : Finset (Fin c → Fin (r + 1))).filter
          (fun v => (k + 1) / 2 ≤ (∑ j, (v j).val) ∧ (∑ j, (v j).val) ≤ k),
        ∏ j, (r + 1 - (v j).val).choose (v j).val := by
  classical
  let indices := (Finset.univ : Finset (Fin c → Fin (r + 1))).filter
      (fun v => (k + 1) / 2 ≤ (∑ j, (v j).val) ∧ (∑ j, (v j).val) ≤ k)
  let fiber (v : Fin c → Fin (r + 1)) :=
    Fintype.piFinset fun j => (words r).filter fun l => l.count true = (v j).val
  have hf {v : Fin c → Fin (r+1)} {w : Fin c → List Bool} :
      w ∈ fiber v ↔ ∀ j, w j ∈ words r ∧ (w j).count true = (v j).val := by
    simp [fiber]
  have hpartition : boundedWords r c k = indices.biUnion fiber := by
    ext w
    constructor
    · intro hw
      obtain ⟨hcols, hlo, hhi⟩ := mem_boundedWords.mp hw
      let v (j : Fin c) : Fin (r + 1) := ⟨(w j).count true,
        Nat.lt_succ_of_le (List.count_le_length.trans_eq (length_of_mem_words (hcols j)))⟩
      exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo, hhi⟩,
        hf.mpr fun j => ⟨hcols j, rfl⟩⟩
    · intro hw
      obtain ⟨v, hv, hcol⟩ := Finset.mem_biUnion.mp hw
      have hvals := hf.mp hcol
      have heq : (∑ j, (w j).count true) = ∑ j, (v j).val :=
        Finset.sum_congr rfl fun j _ => (hvals j).2
      exact mem_boundedWords.mpr ⟨fun j => (hvals j).1, heq ▸ (Finset.mem_filter.mp hv).2⟩
  have hd : (indices : Set (Fin c → Fin (r+1))).PairwiseDisjoint fiber := by
    intro u _ v _ huv
    refine Finset.disjoint_left.mpr fun w hu hv => huv ?_
    exact funext fun j => Fin.ext (((hf.mp hu j).2).symm.trans (hf.mp hv j).2)
  rw [hpartition, Finset.card_biUnion hd]
  simp only [fiber, Fintype.card_piFinset, words_weight_card, indices]

theorem boundedWords_card_le (r c k : ℕ) :
    (boundedWords r c k).card ≤
      ∑ v ∈ (Finset.univ : Finset (Fin c → Fin (r + 1))).filter
          (fun v => (k + 1) / 2 ≤ (∑ j, (v j).val) ∧ (∑ j, (v j).val) ≤ k),
        ∏ j, (r + 1 - (v j).val).choose (v j).val :=
  (boundedWords_card r c k).le

private theorem cells_of_row {m n : ℕ} (s : Finset (Grid m n)) :
    cells (m+2) (row s) = s := by
  ext ⟨i,c⟩
  simp [row, i.isLt]

/-- For a given size, count only marker families whose total weight is feasible. -/
theorem marker_count_bound (m n k : ℕ) :
    (evenSubsets m n k).card ≤ (boundedWords (m+2) (n+2) k).card := by
  classical
  apply card_le_card_of_injOn (fun s c => (wordOf s c).val)
  · intro s hs
    obtain ⟨hk,_⟩ := valid_of_mem hs
    have h := marker_bounds (m+2) (row s)
    rw [cells_of_row, hk, cells_card_eq_sum] at h
    exact mem_boundedWords.mpr ⟨fun c => (wordOf s c).property, h⟩
  · intro s hs t ht he
    apply encoding_injective (valid_of_mem hs).2 (valid_of_mem ht).2
    exact funext fun c => Subtype.ext (congrFun he c)

/-- A size-sensitive bound with only binomial coefficients and finite sums. -/
theorem weight_vector_bound (m n k : ℕ) :
    (evenSubsets m n k).card ≤
      ∑ v ∈ (univ : Finset (Fin (n+2) → Fin ((m+2)+1))).filter
        (fun v => (k+1)/2 ≤ (∑ j, (v j).val) ∧ (∑ j, (v j).val) ≤ k),
          ∏ j, (((m+2)+1)-(v j).val).choose (v j).val :=
  (marker_count_bound m n k).trans (boundedWords_card_le _ _ _)

private def swapGrid {m n : ℕ} (s : Finset (Grid m n)) : Finset (Grid n m) :=
  s.map (Equiv.prodComm _ _).toEmbedding

private theorem swapped_adj {m n : ℕ} (a b : Grid m n) :
    @Adjacent n m a.swap b.swap ↔ Adjacent a b := by
  simp only [Adjacent, Prod.fst_swap, Prod.snd_swap, or_comm]

private theorem swap_twice {m n : ℕ} (s : Finset (Grid m n)) : swapGrid (swapGrid s) = s := by
  ext x
  simp [swapGrid]

private theorem swap_count (m n k : ℕ) : (evenSubsets m n k).card = (evenSubsets n m k).card := by
  classical
  have incl (m n : ℕ) : (evenSubsets m n k).card ≤ (evenSubsets n m k).card := by
    apply card_le_card_of_injOn swapGrid
    · intro s hs
      obtain ⟨hc,hv⟩ := valid_of_mem hs
      apply mem_filter.mpr
      refine ⟨mem_powersetCard.mpr ⟨subset_univ _,by simpa [swapGrid] using hc⟩,?_⟩
      intro x hx
      obtain ⟨v,hv',rfl⟩ := mem_map.mp hx
      have hf := hv v hv'
      convert hf using 1
      unfold swapGrid
      rw [filter_map,card_map]
      apply congrArg card
      apply filter_congr
      intro y _
      exact swapped_adj v y
    · intro s _ t _ he
      simpa only [swap_twice] using congrArg swapGrid he
  exact le_antisymm (incl m n) (incl n m)

/-- The encoding can run along either grid axis. -/
theorem two_way_bound (m n k : ℕ) : (evenSubsets m n k).card ≤
    min ((Nat.fib (m+4))^(n+2)) ((Nat.fib (n+4))^(m+2)) := by
  refine le_min (fib_bound m n k) ?_
  rw [swap_count]
  exact fib_bound n m k

/-- An exponential bound for all cardinalities together, with one extra row of overhead. -/
theorem golden_bound_all (m n : ℕ) :
    (((univ : Finset (Grid m n)).powerset.filter
        (fun s => ∀ x ∈ s, Even (s.filter (Adjacent x)).card)).card : ℝ)
      ≤ Real.goldenRatio ^ ((m+3)*(n+2)) := by
  have h : (Nat.fib (m+4) : ℝ) ≤ Real.goldenRatio ^ (m+3) := by
    have hphi := Real.goldenRatio_mul_fib_succ_add_fib (m+2)
    have hmul : (Nat.fib (m+3) : ℝ) ≤ Real.goldenRatio * (Nat.fib (m+3) : ℝ) :=
      le_mul_of_one_le_left (by positivity) Real.one_lt_goldenRatio.le
    change (Nat.fib ((m+2)+2) : ℝ) ≤ _
    rw [Nat.fib_add_two, Nat.cast_add]
    linarith
  calc
    _ ≤ ((Nat.fib (m+4) : ℝ) ^ (n+2)) := by exact_mod_cast fib_bound_all m n
    _ ≤ (Real.goldenRatio ^ (m+3)) ^ (n+2) := pow_le_pow_left₀ (by positivity) h _
    _ = _ := (pow_mul _ _ _).symm

/-- A numerical illustration valid for every size in a four-by-four square. -/
theorem four_by_four (k : ℕ) : (evenSubsets 2 2 k).card ≤ 4096 := by
  simpa [Nat.fib_add_two] using fib_bound 2 2 k

#print axioms words_weight_card
#print axioms fib_bound
#print axioms fib_bound_all
#print axioms marker_count_bound
#print axioms two_way_bound
#print axioms weight_vector_bound
#print axioms boundedWords_card
#print axioms golden_bound_all
#print axioms four_by_four
end GridCode
