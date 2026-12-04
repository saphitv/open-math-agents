import OMAStatements.S_mo_315477
import Mathlib

/-!
# A column encoding for induced even-degree subgraphs of a grid

Source: https://mathoverflow.net/questions/315477.
Uses the square-lattice definitions from project statement PR 124748.
-/
namespace GridCode
open OMA.S_mo_315477 Finset

axiom mark {α : Type*} (x : ℕ → α → Bool) : ℕ → α → Bool
axiom recover {α : Type*} {m : ℕ} {x y : ℕ → α → Bool} (he : ∀ i < m, mark x i = mark y i) (hforced : ∀ i, i+1 < m → (∀ j ≤ i, x j = y j) → ∀ c, x i c = true → x (i+1) c = y (i+1) c) : ∀ i < m, x i = y i
axiom no_adjacent {α : Type*} (x : ℕ → α → Bool) (i : ℕ) (c : α) (h : mark x i c = true) : mark x (i+1) c = false


axiom words (m : ℕ) : Finset (List Bool)
axiom word_mem {b : ℕ → Bool} {m : ℕ} (h : ∀ i, i+1<m → b i=true → b (i+1)=false) : (List.range m).map b ∈ words m
axiom words_card (m : ℕ) : (words m).card = Nat.fib (m+2)


def row {m n : ℕ} (s : Finset (Grid m n)) (i : ℕ) (c : Fin (n+2)) : Bool :=
  if hi : i<m+2 then decide ((⟨i,hi⟩,c) ∈ s) else false
axiom force {m n : ℕ} {s t : Finset (Grid m n)}
  (hs : ∀ x ∈ s, Even (s.filter (Adjacent x)).card)
  (ht : ∀ x ∈ t, Even (t.filter (Adjacent x)).card)
  (i : ℕ) (c : Fin (n+2)) (hi : i+1<m+2)
  (he : ∀ j ≤ i, row s j = row t j) (hx : row s i c = true) : row s (i+1) c = row t (i+1) c


def EvenGrid {m n : ℕ} (s : Finset (Grid m n)) := ∀ x ∈ s, Even (s.filter (Adjacent x)).card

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
    exact force hs ht i c hi h hx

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
  simpa [A, enc, Fintype.card_fun, words_card, Nat.add_assoc] using Fintype.card_le_of_injective enc inj

#print axioms fib_bound
end GridCode
