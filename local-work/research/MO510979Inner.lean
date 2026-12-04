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

theorem run_postcompose {A T U : Type*} [DecidableEq A] (g : T → U) (s : A → T)
    (w : Trades A) : run (g ∘ s) w = g ∘ run s w := by
  induction w generalizing s with
  | nil => rfl
  | cons p w ih => exact ih (fun i => s (Equiv.swap p.1 p.2 i))

private theorem inner_swap_apply {A B : Type*} [DecidableEq A] [DecidableEq B]
    (a : A) (i j k : B) :
    Equiv.swap (a,i) (a,j) (a,k) = (a,Equiv.swap i j k) := by
  by_cases hk : k = i
  · subst k
    simp
  · by_cases hj : k = j
    · subst k
      simp
    · simp [Equiv.swap_apply_def, hk, hj]

theorem run_inner_apply {A B T : Type*} [DecidableEq A] [DecidableEq B]
    (s : A × B → T) (a : A) (w : Trades B) (b : B) :
    run s (inner a w) (a,b) = run (fun k => s (a,k)) w b := by
  induction w generalizing s with
  | nil => rfl
  | cons p w ih =>
    change run (fun i => s (Equiv.swap (a,p.1) (a,p.2) i)) (inner a w) (a,b) =
      run (fun k => s (a,Equiv.swap p.1 p.2 k)) w b
    rw [ih]
    simp only [inner_swap_apply]

theorem rows_inner {A B : Type*} [DecidableEq A] [DecidableEq B]
    {s : A × B → A × B} {f : A → A} (hs : Rows s f) (a : A) (w : Trades B) :
    Rows (run s (inner a w)) f := by
  induction w generalizing s with
  | nil => exact hs
  | cons p w ih =>
    apply ih
    intro c
    obtain ⟨e, he⟩ := hs c
    by_cases h : c = a
    · subst c
      refine ⟨(Equiv.swap p.1 p.2).trans e, ?_⟩
      intro b
      change s (Equiv.swap (a,p.1) (a,p.2) (a,b)) = (f a,e (Equiv.swap p.1 p.2 b))
      rw [inner_swap_apply, he]
    · refine ⟨e, ?_⟩
      intro b
      change s (Equiv.swap (a,p.1) (a,p.2) (c,b)) = (f c,e b)
      simpa [Equiv.swap_apply_def, h] using he b

theorem seen_inner {A B : Type*} [DecidableEq A] [DecidableEq B]
    {s : A × B → A × B} {f : A → A} (hs : Rows s f) (a : A)
    {w : Trades B} (hw : Covers w) (b j : B) : Seen s (inner a w) (a,b) (f a,j) := by
  obtain ⟨e,he⟩ := hs a
  obtain ⟨u,v,huv,hu⟩ := hw b (e.symm j)
  refine ⟨inner a u,inner a v,by simp [inner, huv], ?_⟩
  rw [run_inner_apply]
  let g : B → A × B := fun k => s (a,k)
  change run (g ∘ id) u b = (f a,j)
  rw [run_postcompose]
  change s (a,run id u b) = (f a,j)
  rw [hu, he, e.apply_symm_apply]

theorem valid_inner {A B : Type*} (a : A) {w : Trades B} (hw : Valid w) :
    Valid (inner a w) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact fun h => hw q hq (congrArg Prod.snd h)

theorem length_inner {A B : Type*} (a : A) (w : Trades B) :
    (inner a w).length = w.length := by simp [inner]

end SwapVisits
