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
    cases hp : p t <;> cases hr : r t <;> simp_all
    omega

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
  have hc : Nat.Coprime n (3*n+1) := by simp
  exact decide_eq_true (hc.of_dvd_right (of_decide_eq_true ht))

private def barrier (q n : ℕ) (xs : List ℕ) : Prop :=
  hits (2*n) xs = 0 ∧ q < pairCount xs + divisors n xs

private instance (q n : ℕ) (xs : List ℕ) : Decidable (barrier q n xs) := by
  unfold barrier
  infer_instance

private theorem barrier_double {q n xs} (h : barrier q n xs) :
    barrier q (2*n) (2*n :: xs) := by
  obtain ⟨hz, hlt⟩ := h
  have heq : pairCount (2*n :: xs) = pairCount xs := by
    change hits (2*n) xs + pairCount xs = _
    omega
  exact ⟨no_hits_double hz, by rw [heq]; have := divisors_double n xs; omega⟩

private theorem barrier_odd {q n xs} (h : barrier q (3*n+1) xs) : q < pairCount (n :: xs) := by
  have hlt := h.2
  have := divisors_le_hits n xs
  change q < hits n xs + pairCount xs
  omega

/-- A finite check of both possible predecessors, with certified pruning criteria. -/
private def checked (q : ℕ) (allowed : ℕ → Bool) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => false
  | fuel+1, n, xs =>
    if q < pairCount xs ∨ barrier q n xs then true else
      decide (pairCount xs = q → 0 < hits (2*n) xs → allowed n = true) &&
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
    {n xs} (tr : Trajectory n xs) (eqn : pairCount xs = q) (hp : 0 < hits (2*n) xs) : allowed n = true := by
  have h : certified q allowed n xs := by
    clear eqn hp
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
      · have := hb.1
        omega
    simp only [checked, if_neg ns, Bool.and_eq_true] at hk
    exact (of_decide_eq_true hk.1.1) eqn hp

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

private theorem hits_twice (n : ℕ) (xs : List ℕ) :
    hits (2*(2*n)) (2*n :: xs) = hits (2*n) xs := by
  simp [hits, List.countP_cons, Nat.coprime_mul_iff_left]

/-- The divisors in a trajectory can pay for all the doubling steps since
the last odd term. An odd predecessor is coprime to every such divisor. -/
private theorem bounds {n xs} (tr : Trajectory n xs) :
    n ≤ 2 ^ (pairCount xs + divisors n xs) ∧
    (0 < hits (2*n) xs → n ≤ 2 ^ pairCount xs) := by
  induction tr with
  | one => simp [pairCount, divisors, hits]
  | @double n xs _ ih =>
    have hd : divisors n xs + 1 ≤ divisors (2*n) (2*n :: xs) := by
      unfold divisors
      simp only [List.countP_cons, dvd_refl, decide_true, if_true, Nat.add_le_add_iff_right]
      exact count_mono xs fun t h => decide_eq_true (dvd_trans (of_decide_eq_true h)
        (show n ∣ 2*n from dvd_mul_left _ _))
    have he : pairCount (2*n :: xs) = hits (2*n) xs + pairCount xs := rfl
    constructor
    · calc
        2*n ≤ 2*(2^(pairCount xs + divisors n xs)) := by omega
        _ = 2^(pairCount xs + divisors n xs + 1) := by simp [pow_succ, Nat.mul_comm]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    · rw [hits_twice]
      intro hp
      have h := ih.2 hp
      calc
        2*n ≤ 2*(2^pairCount xs) := by omega
        _ = 2^(pairCount xs + 1) := by simp [pow_succ, Nat.mul_comm]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  | @odd n xs _ _ _ ih =>
    have hd := divisors_le_hits n xs
    have he : pairCount (n :: xs) = hits n xs + pairCount xs := rfl
    have hb : n ≤ 2 ^ pairCount (n :: xs) := calc
      n ≤ 3*n+1 := by omega
      _ ≤ 2^(pairCount xs + divisors (3*n+1) xs) := ih.1
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    exact ⟨hb.trans (Nat.pow_le_pow_right (by decide) (by omega)), fun _ => hb⟩

/-- Either the trajectory consists entirely of powers of two, or the
odd part of its starting value occurs in the trajectory. -/
private def PowerTail (n : ℕ) (xs : List ℕ) : Prop :=
  ∃ k : ℕ, n = 2^k ∧ xs.length = k ∧ pairCount xs = 0 ∧ ∀ t ∈ xs, 2 ∣ t ∧ t ∣ n

private theorem tail_shape {n xs} (tr : Trajectory n xs) :
    PowerTail n xs ∨ ∃ t ∈ xs, Odd t ∧ t ∣ n := by
  induction tr with
  | one => exact Or.inl ⟨0, rfl, rfl, rfl, by simp⟩
  | @double n xs _ ih =>
    rcases ih with ⟨k,hk,hlen,hq,hd⟩ | ⟨t,ht,ho,hdiv⟩
    · left
      refine ⟨k+1, by simp [hk,pow_succ,Nat.mul_comm], by simp [hlen], ?_, ?_⟩
      · simp only [pairCount, hq, Nat.add_zero, List.countP_eq_zero]
        intro t ht
        simp only [Bool.not_eq_true, decide_eq_false_iff_not]
        intro hc
        have he := (Nat.coprime_mul_iff_left.mp hc).1.odd_of_left
        exact (Nat.not_even_iff_odd.mpr he) (even_iff_two_dvd.mpr (hd t ht).1)
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact ⟨dvd_mul_right .., dvd_refl _⟩
        · exact ⟨(hd t ht).1, dvd_trans (hd t ht).2 (dvd_mul_left ..)⟩
    · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, ho, dvd_trans hdiv (dvd_mul_left ..)⟩
  | @odd n xs _ ho _ _ => exact Or.inr ⟨n, by simp, ho, dvd_refl _⟩

private theorem pow_two_even_exponent {n k : ℕ} (h : 3*n+1 = 2^k) : Even k := by
  by_contra ho
  obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp ho
  have aux : ∀ i : ℕ, (2^(2*i)) % 3 = 1 := by
    intro i
    induction i with
    | zero => decide
    | succ i ih => rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]; omega
  have hm : 2^k % 3 = 2 := by rw [hj, pow_succ, Nat.mul_mod, aux]
  omega

private theorem zero_hits_shape {n xs} (tr : Trajectory n xs) (hz : hits (2*n) xs = 0) :
    pairCount xs = 0 ∨ (Even (pairCount xs) ∧ n ∈ evenFamily (pairCount xs)) := by
  induction tr with
  | one => exact Or.inl rfl
  | @double n xs _ ih =>
    rw [hits_twice] at hz
    have he : pairCount (2*n :: xs) = pairCount xs := by
      change hits (2*n) xs + pairCount xs = _
      omega
    rw [he]
    rcases ih hz with hq | ⟨heven, j, hj⟩
    · exact Or.inl hq
    · exact Or.inr ⟨heven, j+1, by rw [hj, pow_succ]; ring⟩
  | @odd n xs _ ho tail _ =>
    rcases tail_shape tail with ⟨k,hk,hlen,hq,hd⟩ | ⟨t,ht,htodd,htdvd⟩
    · have hc : ∀ t ∈ xs, n.Coprime t := by
        intro t ht
        have h : n.Coprime (3*n+1) := by simp
        exact h.of_dvd_right (hd t ht).2
      have hs : pairCount (n :: xs) = k := by
        simp only [pairCount, hq, Nat.add_zero]
        rw [← hlen, List.countP_eq_length]
        simpa using hc
      rw [hs]
      have he := pow_two_even_exponent hk
      refine Or.inr ⟨he, 0, ?_⟩
      have hp : 4^(k/2) = 2^k := by
        obtain ⟨j,hj⟩ := he
        rw [show k/2=j by omega, show k=2*j by omega, pow_mul]
        rfl
      simp only [pow_zero, Nat.mul_one, hp]
      omega
    · exfalso
      unfold hits at hz
      rw [List.countP_eq_zero] at hz
      have hf := hz t (List.mem_cons_of_mem n ht)
      have hc : n.Coprime (3*n+1) := by simp
      have good : (2*n).Coprime t := Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_two_left.mpr htodd, hc.of_dvd_right htdvd⟩
      simp [good] at hf

/-- Every positive-count start outside the even family lies below an explicit bound. -/
theorem start_bound {n q : ℕ} (hpos : 0 < q) (hf : n ∈ fiber q)
    (outside : ¬ (Even q ∧ n ∈ evenFamily q)) : n ≤ 2^q := by
  obtain ⟨xs, tr, rfl⟩ := hf
  apply (bounds tr).2
  by_contra! hz
  rcases zero_hits_shape tr (by omega) with hz | h
  · omega
  · exact outside h

theorem even_exceptions_finite {q : ℕ} (hpos : 0 < q) :
    (fiber q \ evenFamily q).Finite := by
  apply (Set.finite_Iic (2^q)).subset
  intro n hn
  exact start_bound hpos hn.1 (fun h => hn.2 h.2)

theorem odd_fiber_finite {q : ℕ} (ho : Odd q) : (fiber q).Finite := by
  apply (Set.finite_Iic (2^q)).subset
  intro n hn
  exact start_bound (by obtain ⟨k,hk⟩ := ho; omega) hn (fun h => (Nat.not_even_iff_odd.mpr ho) h.1)

private theorem checked_sound_odd {q : ℕ} {allowed : ℕ → Bool}
    (ho : Odd q) (root : certified q allowed 1 []) {n xs} (ht : Trajectory n xs)
    (he : pairCount xs = q) : allowed n = true := by
  apply checked_sound root ht he
  by_contra! hz
  rcases zero_hits_shape ht (by omega) with h | ⟨h,_⟩
  · obtain ⟨k,hk⟩ := ho
    omega
  · exact (Nat.not_even_iff_odd.mpr ho) (he ▸ h)

private theorem fiber_eq_table {q depth : ℕ} {row : List ℕ} (ho : Odd q)
    (root : checked q row.contains depth 1 [] = true)
    (witnesses : row.all (fun n => (path depth n).any (fun xs => pairCount xs == q)) = true) :
    fiber q = {n | n ∈ row} := by
  ext n
  constructor
  · rintro ⟨xs, ht, hq⟩
    simpa using checked_sound_odd ho ⟨depth, root⟩ ht hq
  · intro hn
    have hw := List.all_eq_true.mp witnesses n hn
    cases hp : path depth n with
    | none => simp [hp] at hw
    | some xs =>
      exact ⟨xs, path_sound hp, by simpa [hp] using hw⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem fiber11 : fiber 11 = {6} := by
  simpa using (fiber_eq_table (q := 11) (depth := 15) (row := [6]) (by decide)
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

private def reportsScore (fuel n q : ℕ) : Bool :=
  (path fuel n).any fun xs => pairCount xs == q

private theorem mem_of_report {fuel n q} (h : reportsScore fuel n q = true) : n ∈ fiber q := by
  unfold reportsScore at h
  cases hp : path fuel n with
  | none => simp [hp] at h
  | some xs => exact ⟨xs, path_sound hp, by simpa [hp] using h⟩

private def gapCheck (q x : ℕ) : Bool :=
  checked q (fun n => decide (n ≤ x ∨ n = x+2)) (q+4) 1 [] &&
    reportsScore (q+4) x q && reportsScore (q+4) (x+2) q

private theorem gapCheck_sound {q x} (ho : Odd q) (h : gapCheck q x = true) : lastGap (fiber q) 2 := by
  simp only [gapCheck, Bool.and_eq_true] at h
  refine ⟨x, mem_of_report h.1.2, mem_of_report h.2, ?_⟩
  rintro n ⟨xs, ht, he⟩
  exact of_decide_eq_true (checked_sound_odd ho ⟨q+4, h.1.1⟩ ht he)

private def oddGapRow (j : ℕ) : Bool :=
  let q := 13+2*j
  gapCheck q (2*((5*2^(q-10)-1)/3)-2)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
theorem odd_gaps_through_35 (j : ℕ) (hj : j < 12) : lastGap (fiber (13+2*j)) 2 := by
  have cert : (List.range 12).all oddGapRow = true := by decide +kernel
  exact gapCheck_sound (Nat.odd_iff.mpr (by omega)) (List.all_eq_true.mp cert j (List.mem_range.mpr hj))

private def evenGapCheck (q x : ℕ) : Bool :=
  checked q (fun n => decide (n ≤ x+1)) (q+4) 1 [] &&
    reportsScore (q+4) x q && reportsScore (q+4) (x+1) q &&
    decide (x+1 < (4^(q/2)-1)/3)

private theorem evenGapCheck_sound {q x} (hq : 0 < q) (h : evenGapCheck q x = true) :
    lastGap (fiber q \ evenFamily q) 1 := by
  simp only [evenGapCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  have low {n : ℕ} (hn : n ≤ x+1) : n ∉ evenFamily q := by
    rintro ⟨k,hk⟩
    have hk' : (4^(q/2)-1)/3 ≤ n := by
      rw [hk]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    omega
  refine ⟨x, ⟨mem_of_report h.1.1.2, low (by omega)⟩,
    ⟨mem_of_report h.1.2, low le_rfl⟩, ?_⟩
  rintro n ⟨⟨xs, ht, he⟩, hout⟩
  have hp : 0 < hits (2*n) xs := by
    by_contra! hz
    rcases zero_hits_shape ht (by omega) with hz | ⟨_,hf⟩
    · omega
    · exact hout (he ▸ hf)
  have hn : n ≤ x+1 := of_decide_eq_true (checked_sound ⟨q+4, h.1.1.1⟩ ht he hp)
  omega

private def evenGapRow (j : ℕ) : Bool :=
  let q := 12+2*j
  evenGapCheck q ((5*2^(q-9)-1)/3-1)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
theorem even_gaps_through_34 (j : ℕ) (hj : j < 12) :
    lastGap (fiber (12+2*j) \ evenFamily (12+2*j)) 1 := by
  have cert : (List.range 12).all evenGapRow = true := by decide +kernel
  exact evenGapCheck_sound (by omega) (List.all_eq_true.mp cert j (List.mem_range.mpr hj))

end OMA.S_oeis_a320227
#print axioms OMA.S_oeis_a320227.start_bound
#print axioms OMA.S_oeis_a320227.odd_fiber_finite
#print axioms OMA.S_oeis_a320227.even_exceptions_finite
#print axioms OMA.S_oeis_a320227.fiber11
#print axioms OMA.S_oeis_a320227.fiber19
#print axioms OMA.S_oeis_a320227.odd_gaps_through_35
#print axioms OMA.S_oeis_a320227.odd_clause_false
#print axioms OMA.S_oeis_a320227.even_gaps_through_34
