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
