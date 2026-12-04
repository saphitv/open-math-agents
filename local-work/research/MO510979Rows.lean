import Mathlib
namespace SwapVisits
abbrev Trades (A : Type*) := List (A × A)
def run {A T : Type*} [DecidableEq A] (s : A → T) (w : Trades A) : A → T :=
  w.foldl (fun st p j => st (Equiv.swap p.1 p.2 j)) s
def Seen {A T : Type*} [DecidableEq A] (s : A → T) (w : Trades A) (i : A) (j : T) : Prop :=
  ∃ u v : Trades A, w = u ++ v ∧ run s u i = j
def Valid {A : Type*} (w : Trades A) : Prop := ∀ p ∈ w, p.1 ≠ p.2
def Covers {A : Type*} [DecidableEq A] (w : Trades A) : Prop := ∀ i j : A, Seen id w i j
def Rows {A B : Type*} (s : A × B → A × B) (f : A → A) : Prop :=
  ∀ a, ∃ e : Equiv.Perm B, ∀ b, s (a,b) = (f a,e b)
def inner {A B : Type*} (a : A) (w : Trades B) : Trades (A × B) :=
  w.map fun p => ((a,p.1),(a,p.2))
def rowSwap {A B : Type*} (a c : A) (bs : List B) : Trades (A × B) :=
  bs.map fun b => ((a,b),(c,b))
theorem run_append {A T : Type*} [DecidableEq A] (s : A → T) (u v : Trades A) :
    run s (u ++ v) = run (run s u) v := List.foldl_append
end SwapVisits

namespace SwapVisits

variable {A B T : Type*}

theorem rowSwap_length (a c : A) (bs : List B) :
    (rowSwap a c bs).length = bs.length := by simp [rowSwap]

theorem rowSwap_valid {a c : A} (hac : a ≠ c) (bs : List B) :
    Valid (rowSwap a c bs) := by
  intro p hp
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp
  exact fun h => hac (congrArg Prod.fst h)

variable [DecidableEq A] [DecidableEq B]

private theorem run_rowSwap_partial (s : A × B → T) (a c : A) (bs : List B)
    (hn : bs.Nodup) (i : A) (b : B) :
    run s (rowSwap a c bs) (i,b) =
      if b ∈ bs then s (Equiv.swap a c i,b) else s (i,b) := by
  induction bs generalizing s with
  | nil => simp [rowSwap, run]
  | cons d ds ih =>
    obtain ⟨hd, ht⟩ := List.nodup_cons.mp hn
    change run (fun p => s (Equiv.swap (a,d) (c,d) p)) (rowSwap a c ds) (i,b) = _
    rw [ih _ ht]
    by_cases h : b = d
    · subst d
      by_cases ha : i = a <;> by_cases hc : i = c <;>
        simp [hd, Equiv.swap_apply_def, ha, hc]
    · by_cases hb : b ∈ ds <;> simp [hb, h, Equiv.swap_apply_def]

theorem run_rowSwap (s : A × B → T) (a c : A) (bs : List B)
    (hn : bs.Nodup) (hall : ∀ b, b ∈ bs) (i : A) (b : B) :
    run s (rowSwap a c bs) (i,b) = s (Equiv.swap a c i,b) := by
  simpa [hall b] using run_rowSwap_partial s a c bs hn i b

theorem rows_rowSwap {s : A × B → A × B} {f : A → A} (hs : Rows s f)
    (a c : A) (bs : List B) (hn : bs.Nodup) (hall : ∀ b, b ∈ bs) :
    Rows (run s (rowSwap a c bs)) (fun i => f (Equiv.swap a c i)) := by
  intro i
  obtain ⟨e, he⟩ := hs (Equiv.swap a c i)
  exact ⟨e, fun b => (run_rowSwap s a c bs hn hall i b).trans (he b)⟩

end SwapVisits
