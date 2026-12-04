import Mathlib

/-!
# The two largest exceptional starts in the fibers of OEIS A320227

Source: https://oeis.org/A320227
Credit: @saphitv

A trajectory ends at the first 1 and omits that 1. Each unordered pair of
coprime terms is counted once. We read the odd range literally as starting at
11, as printed in the entry, even though its table gives a singleton there.
-/

namespace OMA.S_oeis_a320227

/-- The finite Collatz trajectory from a positive integer up to, and excluding, 1. -/
inductive Trajectory : ℕ → List ℕ → Prop
  | one : Trajectory 1 []
  | double {n xs} : Trajectory n xs → Trajectory (2 * n) (2 * n :: xs)
  | odd {n xs} : 1 < n → Odd n → Trajectory (3 * n + 1) xs → Trajectory n (n :: xs)

/-- Number of coprime pairs of distinct positions, counting each pair once. -/
def pairCount : List ℕ → ℕ
  | [] => 0
  | n :: xs => xs.countP (fun t => decide (n.Coprime t)) + pairCount xs

def fiber (q : ℕ) : Set ℕ := {n | ∃ xs, Trajectory n xs ∧ pairCount xs = q}

/-- The explicit infinite family singled out in the even rows of the source. -/
def evenFamily (q : ℕ) : Set ℕ :=
  {n | ∃ k : ℕ, n = ((4 ^ (q / 2) - 1) / 3) * 2 ^ k}

/-- The largest two elements of s are x and x + gap. -/
def lastGap (s : Set ℕ) (gap : ℕ) : Prop :=
  ∃ x : ℕ, x ∈ s ∧ x + gap ∈ s ∧ ∀ t ∈ s, t ≤ x ∨ t = x + gap

private def hits (n : ℕ) (xs : List ℕ) := xs.countP fun t => decide (n.Coprime t)
private def divisors (n : ℕ) (xs : List ℕ) := xs.countP fun t => decide (t ∣ n)

/-- If a double has no coprime partner, a further double has none either. -/
private theorem no_hits_double {n : ℕ} {xs : List ℕ} (h : hits (2*n) xs = 0) :
    hits (2*(2*n)) (2*n :: xs) = 0 := by
  have he : ¬ Nat.Coprime (2*(2*n)) (2*n) := by
    intro hc
    have := hc.gcd_eq_one
    have hd := Nat.dvd_gcd (show 2 ∣ 2*(2*n) from dvd_mul_right _ _) (show 2 ∣ 2*n from dvd_mul_right _ _)
    omega
  unfold hits at *
  simp only [List.countP_cons, decide_eq_true_eq, he, if_false, Nat.add_zero]
  rw [List.countP_eq_zero] at h ⊢
  intro t ht
  simpa using fun (hc : Nat.Coprime (2*(2*n)) t) =>
    (show ¬ Nat.Coprime (2*n) t by simpa using h t ht) (hc.of_dvd_left (dvd_mul_left _ _))

private theorem count_mono {p r : ℕ → Bool} (xs : List ℕ)
    (imp : ∀ t, p t = true → r t = true) : xs.countP p ≤ xs.countP r := by
  induction xs with
  | nil => simp
  | cons t ts ih =>
    simp only [List.countP_cons]
    cases hp : p t <;> cases hr : r t <;> simp_all <;> omega

private theorem divisors_double (n : ℕ) (xs : List ℕ) :
    divisors n xs ≤ divisors (2*n) (2*n :: xs) := by
  unfold divisors
  simp only [List.countP_cons, dvd_refl, decide_true, if_true]
  exact (count_mono xs (fun t h => decide_eq_true <| dvd_trans (of_decide_eq_true h)
    (show n ∣ 2*n from dvd_mul_left _ _))).trans (by omega)

private theorem divisors_le_hits (n : ℕ) (xs : List ℕ) :
    divisors (3*n+1) xs ≤ hits n xs := by
  apply count_mono
  intro t ht
  have hc : Nat.Coprime n (3*n+1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    exact Nat.dvd_one.mp (by
      have h := Nat.gcd_dvd_right n (3*n+1)
      have h' : n.gcd (3*n+1) ∣ 3*n := dvd_trans (Nat.gcd_dvd_left ..) (dvd_mul_left _ _)
      simpa using Nat.dvd_sub h h')
  exact decide_eq_true (hc.of_dvd_right (of_decide_eq_true ht))

private def barrier (q n : ℕ) (xs : List ℕ) : Prop :=
  pairCount xs ≠ q ∧ hits (2*n) xs = 0 ∧ q < pairCount xs + divisors n xs

private instance (q n : ℕ) (xs : List ℕ) : Decidable (barrier q n xs) := by
  unfold barrier
  infer_instance

private theorem barrier_double {q n xs} (h : barrier q n xs) :
    barrier q (2*n) (2*n :: xs) := by
  obtain ⟨hne, hz, hlt⟩ := h
  have heq : pairCount (2*n :: xs) = pairCount xs := by
    change hits (2*n) xs + pairCount xs = _
    omega
  exact ⟨heq ▸ hne, no_hits_double hz, by rw [heq]; have := divisors_double n xs; omega⟩

private theorem barrier_odd {q n xs} (h : barrier q (3*n+1) xs) : q < pairCount (n :: xs) := by
  have hlt := h.2.2
  have := divisors_le_hits n xs
  change q < hits n xs + pairCount xs
  omega

/-- A finite check of both possible predecessors, with certified pruning criteria. -/
private def checked (q : ℕ) (allowed : ℕ → Bool) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => false
  | fuel+1, n, xs =>
    if q < pairCount xs ∨ barrier q n xs then true else
      decide (pairCount xs = q → allowed n = true) &&
      checked q allowed fuel (2*n) (2*n :: xs) &&
      (let p := (n-1)/3
       if 1 < p ∧ Odd p ∧ 3*p+1 = n then checked q allowed fuel p (p :: xs) else true)

private def certified (q : ℕ) (allowed : ℕ → Bool) (n : ℕ) (xs : List ℕ) : Prop :=
  ∃ fuel, checked q allowed fuel n xs = true

private theorem cert_prune {q n xs} {allowed : ℕ → Bool}
    (h : q < pairCount xs ∨ barrier q n xs) : certified q allowed n xs :=
  ⟨1, by simp [checked, h]⟩

private theorem cert_double {q n xs} {allowed : ℕ → Bool} (h : certified q allowed n xs) :
    certified q allowed (2*n) (2*n :: xs) := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero => simp [checked] at hk
  | succ k =>
    by_cases stop : q < pairCount xs ∨ barrier q n xs
    · apply cert_prune
      rcases stop with hi | hb
      · exact Or.inl (by simp only [pairCount]; omega)
      · exact Or.inr (barrier_double hb)
    · simp only [checked, if_neg stop, Bool.and_eq_true] at hk
      exact ⟨k, hk.1.2⟩

private theorem cert_odd {q n xs} {allowed : ℕ → Bool} (gt : 1 < n) (ho : Odd n)
    (h : certified q allowed (3*n+1) xs) : certified q allowed n (n :: xs) := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero => simp [checked] at hk
  | succ k =>
    by_cases stop : q < pairCount xs ∨ barrier q (3*n+1) xs
    · apply cert_prune
      rcases stop with hi | hb
      · exact Or.inl (by simp only [pairCount]; omega)
      · exact Or.inl (barrier_odd hb)
    · have idx : (3*n+1-1)/3 = n := by omega
      simp only [checked, if_neg stop, idx, gt, ho, and_self, if_true, Bool.and_eq_true] at hk
      exact ⟨k, hk.2⟩

private theorem checked_sound {q : ℕ} {allowed : ℕ → Bool} (root : certified q allowed 1 [])
    {n xs} (tr : Trajectory n xs) (eqn : pairCount xs = q) : allowed n = true := by
  have h : certified q allowed n xs := by
    clear eqn
    induction tr with
    | one => exact root
    | double _ ih => exact cert_double ih
    | odd gt ho _ ih => exact cert_odd gt ho ih
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero => simp [checked] at hk
  | succ k =>
    have ns : ¬(q < pairCount xs ∨ barrier q n xs) := by
      rintro (ht | hb)
      · omega
      · exact hb.1 eqn
    simp only [checked, if_neg ns, Bool.and_eq_true] at hk
    exact (of_decide_eq_true hk.1.1) eqn

/-- Compute a positive finite trajectory within a given number of recursive calls. -/
private def path : ℕ → ℕ → Option (List ℕ)
  | 0, _ => none
  | fuel+1, n =>
    if n = 1 then some [] else
    if n = 0 then none else
    if n % 2 = 0 then (path fuel (n/2)).map (n :: ·)
    else (path fuel (3*n+1)).map (n :: ·)

private theorem path_sound {fuel n xs} (h : path fuel n = some xs) : Trajectory n xs := by
  induction fuel generalizing n xs with
  | zero => simp [path] at h
  | succ k ih =>
    simp only [path] at h
    split at h
    · subst n
      cases h
      exact .one
    split at h
    · contradiction
    split at h
    · rename_i he
      cases ht : path k (n/2) with
      | none => simp [ht] at h
      | some ys =>
        simp [ht] at h
        subst xs
        have hh := Trajectory.double (ih ht)
        rwa [show 2 * (n/2) = n by omega] at hh
    · rename_i ho
      cases ht : path k (3*n+1) with
      | none => simp [ht] at h
      | some ys =>
        simp [ht] at h
        subst xs
        exact .odd (by omega) (Nat.odd_iff.mpr (by omega)) (ih ht)

private theorem fiber_eq_table {q depth : ℕ} {row : List ℕ}
    (root : checked q row.contains depth 1 [] = true)
    (witnesses : row.all (fun n => (path depth n).any (fun xs => pairCount xs == q)) = true) :
    fiber q = {n | n ∈ row} := by
  ext n
  constructor
  · rintro ⟨xs, ht, hq⟩
    simpa using checked_sound ⟨depth, root⟩ ht hq
  · intro hn
    have hw := List.all_eq_true.mp witnesses n hn
    cases hp : path depth n with
    | none => simp [hp] at hw
    | some xs =>
      exact ⟨xs, path_sound hp, by simpa [hp] using hw⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem fiber11 : fiber 11 = {6} := by
  simpa using (fiber_eq_table (q := 11) (depth := 15) (row := [6])
    (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem fiber19 : fiber 19 = {n | n ∈ ([113,1536,1664,1696,1704,1706] : List ℕ)} := by
  apply fiber_eq_table (depth := 23) <;> decide +kernel

theorem no_last_pair_at_eleven : ¬ lastGap (fiber 11) 2 := by
  rintro ⟨x, hx, hx2, _⟩
  rw [fiber11] at hx hx2
  change x = 6 at hx
  change x+2 = 6 at hx2
  omega

theorem odd_clause_false :
    ¬ (∀ q : ℕ, 11 ≤ q → Odd q → (fiber q).Finite ∧ lastGap (fiber q) 2) := by
  intro h
  exact no_last_pair_at_eleven (h 11 le_rfl (by decide)).2

end OMA.S_oeis_a320227
#print axioms OMA.S_oeis_a320227.fiber11
#print axioms OMA.S_oeis_a320227.fiber19
#print axioms OMA.S_oeis_a320227.odd_clause_false
