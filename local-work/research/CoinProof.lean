import Mathlib

/-!
# The Grundy function of the binary matrix coin-turning game

Source: Gro-Tsen, https://mathoverflow.net/questions/265370 (CC BY-SA 3.0).
Credit: @saphitv

Bit i*n+j records the coin in row i and column j. The source's bottommost,
then rightmost, changed coin is therefore the highest changed bit. Write the
nim-value of each one-head board on its square. The proposed algorithm computes
these labels in order and takes their bitwise XOR on the occupied squares.
This specializes the standard coin-turning decomposition to the rank restriction.
-/

namespace OMA.S_mo_265370

def board (n mask : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j => if mask.testBit (i.val * n + j.val) then 1 else 0

/-- A binary matrix of rank d has exactly 2^d distinct output vectors. -/
def allowed (n r mask : ℕ) : Bool :=
  decide ((Finset.univ.image (board n mask).mulVec).card ≤ 2^r)

/-- The least nonnegative integer absent from a finite set of options. -/
def mex (s : Finset ℕ) : ℕ := Nat.find (Infinite.exists_notMem_finset s)

/-- The label list is stored highest bit first. -/
def xorValue : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: tail, x =>
    if x < 2^tail.length then xorValue tail x
    else a ^^^ xorValue tail (x - 2^tail.length)

/-- Only a one-head board needs a new mex calculation. Every smaller option
uses labels already computed for earlier squares. -/
def labels (n r : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 =>
    let prev := labels n r k
    let targets := (Finset.range (2^k)).filter (fun y => allowed n r (2^k ^^^ y))
    mex (targets.image (xorValue prev)) :: prev

/-- The two defining conditions for a Grundy value: a move cannot keep it
unchanged, and every smaller nonnegative value is reachable in one move. -/
def IsGrundy (n r : ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ x < 2^(n*n),
    (∀ y < x, (board n (x ^^^ y)).rank ≤ r → g y ≠ g x) ∧
    (∀ v < g x, ∃ y < x, (board n (x ^^^ y)).rank ≤ r ∧ g y = v)

private def nim (ok : ℕ → Bool) (x : ℕ) : ℕ :=
  mex ((((Finset.range x).attach.filter fun y => ok (x ^^^ y.val)).image
    fun y => nim ok y.val))
termination_by x
decreasing_by exact Finset.mem_range.mp y.property

private lemma nim_eq_ordinary (ok : ℕ → Bool) (x : ℕ) :
    nim ok x = mex (((Finset.range x).filter fun y => ok (x ^^^ y)).image (nim ok)) := by
  conv_lhs => rw [nim]
  congr 1
  ext z
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
    Finset.mem_range, Subtype.exists, Finset.mem_range]
  grind

private def Rules (ok : ℕ → Bool) (g : ℕ → ℕ) : Prop := ∀ x,
    (∀ y < x, ok (x ^^^ y) → g y ≠ g x) ∧
    (∀ v < g x, ∃ y < x, ok (x ^^^ y) ∧ g y = v)

private lemma nim_rules (ok : ℕ → Bool) : Rules ok (nim ok) := by
  intro x
  let s := ((Finset.range x).filter fun y => ok (x ^^^ y)).image (nim ok)
  have mem (v : ℕ) : v ∈ s ↔ ∃ y < x, ok (x ^^^ y) ∧ nim ok y = v := by
    simp [s, and_assoc]
  have h : nim ok x = Nat.find (Infinite.exists_notMem_finset s) := nim_eq_ordinary ok x
  constructor
  · intro y hy hok e
    exact Nat.find_spec (Infinite.exists_notMem_finset s) (mem _ |>.2 ⟨y, hy, hok, e.trans h⟩)
  · intro v hv
    exact (mem v).1 (not_not.mp (Nat.find_min (Infinite.exists_notMem_finset s) (h ▸ hv)))

private lemma grundy_xor {ok : ℕ → Bool} {g : ℕ → ℕ} (rules : Rules ok g) (a b : ℕ) :
    g (a ^^^ b) = g a ^^^ g b := by
  suffices all : ∀ N x y z : ℕ, x+y+z = N → x = y ^^^ z → g x = g y ^^^ g z by
    exact all _ _ _ _ rfl rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    have prevent (x y z : ℕ) (sz : x+y+z = N) (eq : x = y ^^^ z) :
        ¬ g y ^^^ g z < g x := by
      intro hlt
      obtain ⟨u, hu, allowedMove, gu⟩ := (rules x).2 _ hlt
      rcases Nat.lt_xor_cases (eq ▸ hu) with left | right
      · have mask : y ^^^ (u ^^^ z) = x ^^^ u := by rw [eq]; ac_rfl
        have e := ih ((u ^^^ z) + u + z) (by omega) (u ^^^ z) u z rfl rfl
        rw [gu, Nat.xor_xor_cancel_right] at e
        exact (rules y).1 _ left (mask.symm ▸ allowedMove) e
      · have mask : z ^^^ (u ^^^ y) = x ^^^ u := by rw [eq]; ac_rfl
        have e := ih ((u ^^^ y) + u + y) (by omega) (u ^^^ y) u y rfl rfl
        rw [gu, Nat.xor_comm (g y) (g z), Nat.xor_xor_cancel_right] at e
        exact (rules z).1 _ right (mask.symm ▸ allowedMove) e
    intro x y z sz eq
    by_contra ne
    have nz : g x ^^^ g y ^^^ g z ≠ 0 := by
      rw [Nat.xor_assoc]
      exact Nat.xor_ne_zero_iff.mpr ne
    rcases Nat.xor_trichotomy nz with h | h | h
    · exact prevent x y z sz eq h
    · apply prevent y z x (by omega) _ h
      rw [eq, Nat.xor_left_comm, Nat.xor_self, Nat.xor_zero]
    · apply prevent z x y (by omega) _ h
      rw [eq, Nat.xor_comm y z, Nat.xor_xor_cancel_right]

private lemma allowed_iff (n r mask : ℕ) :
    allowed n r mask = true ↔ (board n mask).rank ≤ r := by
  classical
  let A := board n mask
  let W := LinearMap.range A.mulVecLin
  have hc : (Finset.univ.image A.mulVec).card = 2 ^ A.rank := by
    calc
      _ = (Set.range A.mulVec).toFinset.card := by rw [Set.toFinset_range]
      _ = Fintype.card W := by rw [Set.toFinset_card]; rfl
      _ = _ := by
        rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := W), ZMod.card]
        rfl
  simp only [allowed, decide_eq_true_eq]
  change (Finset.univ.image A.mulVec).card ≤ 2^r ↔ _
  rw [hc]
  exact Nat.pow_le_pow_iff_right (by decide : 1 < 2)

private lemma labels_length (n r k : ℕ) : (labels n r k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [labels, ih]

private lemma pivot_xor {k y : ℕ} (hy : y < 2^k) : 2^k ^^^ y = 2^k + y := by
  calc
    _ = _ := (Nat.mod_add_div (2^k ^^^ y) (2^k)).symm
    _ = _ := by simp [Nat.xor_div_two_pow, Nat.xor_mod_two_pow, Nat.div_eq_of_lt hy,
                        Nat.mod_eq_of_lt hy, Nat.add_comm]

private lemma values_correct (n r k : ℕ) (x : ℕ) (hx : x < 2^k) :
    xorValue (labels n r k) x = nim (allowed n r) x := by
  induction k generalizing x with
  | zero =>
    obtain rfl : x = 0 := by simpa using hx
    rw [nim_eq_ordinary]
    simp only [Finset.range_zero, Finset.filter_empty, Finset.image_empty, labels, xorValue, mex]
    exact (Nat.le_antisymm (Nat.find_min' _ (Finset.notMem_empty 0)) (Nat.zero_le _)).symm
  | succ k ih =>
    let ok := allowed n r
    let g := nim ok
    have single : mex (((Finset.range (2^k)).filter fun y => ok (2^k ^^^ y)).image
        (xorValue (labels n r k))) = g (2^k) := by
      rw [show g (2^k) = _ from nim_eq_ordinary ok (2^k)]
      congr 1
      exact Finset.image_congr (fun y hy => ih y (Finset.mem_range.mp (Finset.mem_filter.mp hy).1))
    change xorValue (_ :: labels n r k) x = g x
    simp only [xorValue, labels_length]
    split_ifs with low
    · exact ih _ low
    · have hs : x - 2^k < 2^k := by rw [pow_succ] at hx; omega
      have hx' : 2^k ^^^ (x - 2^k) = x := by rw [pivot_xor hs]; omega
      rw [single, ih _ hs]
      exact (grundy_xor (nim_rules ok) (2^k) (x - 2^k)).symm.trans (congrArg g hx')

theorem checked : ∀ n r : ℕ, 1 ≤ r → IsGrundy n r (xorValue (labels n r (n*n))) := by
  intro n r _ x hx
  rcases nim_rules (allowed n r) x with ⟨avoid, reach⟩
  rw [values_correct n r _ x hx]
  constructor
  · intro y hy hRank
    rw [values_correct n r _ y (hy.trans hx)]
    exact avoid y hy ((allowed_iff ..).2 hRank)
  · intro v hv
    obtain ⟨y, hy, hmask, e⟩ := reach v hv
    exact ⟨y, hy, (allowed_iff ..).1 hmask, (values_correct n r _ y (hy.trans hx)).trans e⟩
#print axioms checked

#eval (labels 3 2 9).reverse
end OMA.S_mo_265370
