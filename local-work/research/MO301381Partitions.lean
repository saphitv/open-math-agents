import Mathlib

namespace OMA.S_mo_301381

abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Round (n : ℕ) := Finset (Edge n)

def edges (n : ℕ) : Finset (Edge n) := Finset.univ.filter (fun e => e.1 < e.2)

def pairMask {n : ℕ} (f : Fin n → Fin n) : Round n :=
  (edges n).filter (fun e => f e.1 = f e.2)

/-- Each block is named by the first vertex in it. When a vertex is added,
it can join any existing block or start a new block of its own. -/
def partitionCodes : (n : ℕ) → Finset (Fin n → Fin n)
  | 0 => {Fin.elim0}
  | n+1 => (partitionCodes n).biUnion fun c =>
    (insert (Fin.last n) (Finset.univ.image fun i => (c i).castSucc)).image fun t =>
      Fin.lastCases t (fun i => (c i).castSucc)

/-- Possible rounds, represented by their sets of meeting pairs. -/
def rounds (n : ℕ) : Finset (Round n) := (partitionCodes n).image pairMask

private theorem represent_labels {α : Type*} :
    ∀ {n : ℕ} (f : Fin n → α), ∃ c ∈ partitionCodes n, ∀ i j, c i = c j ↔ f i = f j := by
  intro n
  induction n with
  | zero =>
    intro f
    exact ⟨Fin.elim0, Finset.mem_singleton_self _, fun i => i.elim0⟩
  | succ n ih =>
    intro f
    obtain ⟨c, hc, heq⟩ := ih (fun i => f i.castSucc)
    have extend (t : Fin (n+1))
        (ht : t ∈ insert (Fin.last n) (Finset.univ.image fun i => (c i).castSucc))
        (hmatch : ∀ j, t = (c j).castSucc ↔ f (Fin.last n) = f j.castSucc) :
        ∃ d ∈ partitionCodes (n+1), ∀ i j, d i = d j ↔ f i = f j := by
      refine ⟨Fin.lastCases t (fun i => (c i).castSucc), ?_, ?_⟩
      · exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_image_of_mem _ ht⟩
      · intro i j
        refine Fin.lastCases ?_ (fun x => ?_) i <;> refine Fin.lastCases ?_ (fun y => ?_) j
        · simp
        · simpa using hmatch _
        · simpa [eq_comm] using hmatch x
        · simpa using heq x _
    by_cases h : ∃ i : Fin n, f (Fin.last n) = f i.castSucc
    · obtain ⟨i, hi⟩ := h
      apply extend (c i).castSucc (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      intro j
      simpa [hi] using heq i j
    · apply extend (Fin.last n) (Finset.mem_insert_self _ _)
      intro j
      constructor
      · intro hj
        have he := congrArg Fin.val hj
        simp only [Fin.val_last, Fin.val_castSucc] at he
        exact (Nat.ne_of_lt (c j).isLt he.symm).elim
      · intro hj
        exact (h ⟨j,hj⟩).elim

theorem mem_rounds {n : ℕ} {r : Round n} :
    r ∈ rounds n ↔ ∃ f : Fin n → Fin n, pairMask f = r := by
  constructor
  · rintro hr
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hr
    exact ⟨c,hc⟩
  · rintro ⟨f,rfl⟩
    obtain ⟨c,hc,heq⟩ := represent_labels f
    apply Finset.mem_image.mpr
    refine ⟨c,hc,?_⟩
    ext e
    simp [pairMask, heq]

end OMA.S_mo_301381

#print axioms OMA.S_mo_301381.mem_rounds
