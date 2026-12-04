import Mathlib

/-!
# Prime distances to OEIS A240583

Source: https://oeis.org/A240583
Credit: @saphitv

We read McEachen's “adjacent” as distance one, and “nearly always” as
natural density one among even integers. The entry also asks for the next
exception beyond the reported search. We record this quantity in `nextException`, using
infinity when no later exception exists.
-/

namespace OMA.S_oeis_a240583

/-- Membership in A240583, using both nonsquare tests in the OEIS program. -/
def IsTerm (p : ℕ) : Prop :=
  let q := p / 2
  p.Prime ∧ p = 2 * q + 1 ∧ q % 4 = 3 ∧ Squarefree q ∧
    ¬ IsSquare (4 * p - q) ∧ ¬ IsSquare (q + 1)

/-- One sequence term lies at distance at most E and is either adjacent or at prime distance. -/
def Covered (E : ℕ) : Prop :=
  ∃ p ∈ Finset.range (2 * E + 1), IsTerm p ∧ Nat.dist E p ≤ E ∧
    (Nat.dist E p = 1 ∨ (Nat.dist E p).Prime)

def Exceptional (E : ℕ) : Prop := 47 < E ∧ Even E ∧ ¬ Covered E

def laterExceptions : Set ℕ := {E | 1488694 < E ∧ Exceptional E}

/-- The first exception beyond the reported cutoff, or infinity if the set is empty. -/
noncomputable def nextException : WithTop ℕ :=
  sInf ((fun E : ℕ => (E : WithTop ℕ)) '' laterExceptions)

/-- The denominator N counts the even integers 0, 2, ..., 2(N-1). -/
noncomputable def exceptionCount (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter (fun j => Exceptional (2 * j))).card

end OMA.S_oeis_a240583

namespace OMA.S_oeis_a240583

private instance (p : ℕ) : Decidable (IsTerm p) := by unfold IsTerm; infer_instance
private instance (e : ℕ) : Decidable (Covered e) := by unfold Covered; infer_instance
private instance (e : ℕ) : Decidable (Exceptional e) := by unfold Exceptional; infer_instance

set_option maxRecDepth 5000 in
theorem term223 : IsTerm 223 := by decide +kernel

theorem witnesses223 : Covered 134 ∧ Covered 212 := by
  exact ⟨⟨223, by decide, term223, by decide⟩, ⟨223, by decide, term223, by decide⟩⟩

set_option maxRecDepth 5000 in
theorem exceptions104and128 : Exceptional 104 ∧ Exceptional 128 := by decide +kernel

theorem early_correction : ¬ Exceptional 134 ∧ ¬ Exceptional 212 :=
  ⟨fun h => h.2.2 witnesses223.1, fun h => h.2.2 witnesses223.2⟩

end OMA.S_oeis_a240583
namespace OMA.S_oeis_a240583

private def certifiedPrime (R n : ℕ) : Bool :=
  if n ≤ R then decide n.Prime
  else decide (n ≤ R*R ∧ n.gcd R.factorial = 1)

private theorem certifiedPrime_sound {R n : ℕ} (h : certifiedPrime R n = true) : n.Prime := by
  unfold certifiedPrime at h
  split at h
  · exact of_decide_eq_true h
  · rename_i hn
    obtain ⟨hs, hg⟩ := of_decide_eq_true h
    by_contra hc
    have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hc
    have hb : n.minFac ≤ R := by nlinarith
    have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial (Nat.minFac_pos _) hb)
    rw [hg, Nat.dvd_one] at hd
    have h2 : 2 ≤ n := by by_contra! hn2; interval_cases n <;> simp_all
    exact (Nat.minFac_prime (by omega : n ≠ 1)).ne_one hd

private def checkSquarefree (q : ℕ) : Bool :=
  decide (0 < q) && (List.range (q.sqrt+1)).all (fun j => decide (j < 2 ∨ q % (j*j) ≠ 0))

private theorem checkSquarefree_sound {q : ℕ} (h : checkSquarefree q = true) : Squarefree q := by
  obtain ⟨h0,hf⟩ := Bool.and_eq_true_iff.mp h
  have hq := of_decide_eq_true h0
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro j hj hd
  have hjq := Nat.le_sqrt.mpr (Nat.le_of_dvd hq hd)
  have ht := (of_decide_eq_true (List.all_eq_true.mp hf j (List.mem_range.mpr (by omega)))).resolve_left
    (Nat.not_lt.mpr hj.two_le)
  exact ht (Nat.mod_eq_zero_of_dvd hd)

private theorem notSquare_of_check (n : ℕ) (h : n.sqrt*n.sqrt ≠ n) : ¬ IsSquare n := by
  rintro ⟨x, rfl⟩
  exact h (by simp)

private def checkTerm (p : ℕ) : Bool :=
  let q := p/2
  let u := 4*p-q
  let v := q+1
  certifiedPrime 1250 p && decide (p = 2*q+1 ∧ q%4 = 3) && checkSquarefree q &&
    decide (u.sqrt*u.sqrt ≠ u ∧ v.sqrt*v.sqrt ≠ v)

private theorem checkTerm_sound {p : ℕ} (h : checkTerm p = true) : IsTerm p := by
  simp only [checkTerm, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨certifiedPrime_sound h.1.1.1, h.1.1.2.1, h.1.1.2.2, checkSquarefree_sound h.1.2,
    notSquare_of_check _ h.2.1, notSquare_of_check _ h.2.2⟩



/-- A list of candidate witnesses covers a run of consecutive even numbers,
apart from entries explicitly reserved for separate checking. -/
private def checkWindow (ps reserved : List ℕ) (start count : ℕ) : Bool :=
  (List.range count).all fun j =>
    let e := start + 2*j
    reserved.contains e || ps.any (fun p =>
      (decide (p ≤ 2*e ∧ Nat.dist e p ≤ e)) && (decide (Nat.dist e p = 1) || certifiedPrime 127 (Nat.dist e p)))

private theorem checkWindow_sound {ps reserved : List ℕ} {start count j : ℕ}
    (terms : ∀ p ∈ ps, IsTerm p) (ok : checkWindow ps reserved start count = true)
    (hj : j < count) : start + 2*j ∈ reserved ∨ Covered (start + 2*j) := by
  have h := List.all_eq_true.mp ok j (List.mem_range.mpr hj)
  rcases Bool.or_eq_true_iff.mp h with hx | hx
  · exact Or.inl (by simpa using hx)
  · obtain ⟨p, hp, hd⟩ := List.any_eq_true.mp hx
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hd
    obtain ⟨⟨hsize, hdist⟩, hor⟩ := hd
    exact Or.inr ⟨p, Finset.mem_range.mpr (by omega), terms p hp, hdist, hor.imp_right certifiedPrime_sound⟩

private def earlyBank : List ℕ := [167, 439, 863, 367, 1831, 239, 79, 1871, 223, 983, 47, 1087, 911, 1231, 2383, 719, 191, 607, 263, 823]

set_option maxRecDepth 15000 in
private theorem earlyTerms : ∀ p ∈ earlyBank, IsTerm p := by
  have hc : earlyBank.all checkTerm = true := by decide +kernel
  exact fun p hp => checkTerm_sound (List.all_eq_true.mp hc p hp)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem earlyChecks : checkWindow earlyBank [104, 128] 48 2477 = true := by decide +kernel

private def laterBank : List ℕ := [1493719, 1493207, 1492103, 1493071, 1499471, 1492303, 1494359, 1494607, 1498391, 1491271, 1488959, 1498279, 1495687, 1490183, 1487383, 1496927, 1492879, 1495463, 1487623, 1487159, 1487743]

set_option maxRecDepth 15000 in
private theorem laterTerms : ∀ p ∈ laterBank, IsTerm p := by
  have hc : laterBank.all checkTerm = true := by decide +kernel
  exact fun p hp => checkTerm_sound (List.all_eq_true.mp hc p hp)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem laterChecks : checkWindow laterBank [] 1488696 5653 = true := by decide +kernel

theorem early_range (e : ℕ) (h : e ≤ 5000) :
    Exceptional e ↔ e = 104 ∨ e = 128 := by
  constructor
  · rintro ⟨he, ⟨k, hk⟩, hno⟩
    have hj : k - 24 < 2477 := by omega
    have ha : 48 + 2*(k-24) = e := by omega
    have hc := checkWindow_sound earlyTerms earlyChecks hj
    rw [ha] at hc
    simpa using hc.resolve_right hno
  · rintro (rfl | rfl)
    · exact exceptions104and128.1
    · exact exceptions104and128.2

theorem later_range {e : ℕ} (lo : 1488694 < e) (hi : e ≤ 1500000) : ¬ Exceptional e := by
  rintro ⟨_, ⟨k, hk⟩, hno⟩
  have hj : k - 744348 < 5653 := by omega
  have ha : 1488696 + 2*(k-744348) = e := by omega
  have hc := checkWindow_sound laterTerms laterChecks hj
  rw [ha] at hc
  exact hno (hc.resolve_left (by simp))

/-- Any later exception is at least 1,500,002. This includes the case of infinity. -/
theorem nextException_lower : (1500002 : WithTop ℕ) ≤ nextException := by
  apply le_sInf
  rintro _ ⟨e, ⟨lo, he⟩, rfl⟩
  have hb : 1500000 < e := by
    by_contra! hn
    exact later_range lo hn he
  obtain ⟨k, hk⟩ := he.2.1
  exact WithTop.coe_le_coe.mpr (show (1500002 : ℕ) ≤ e by omega)

end OMA.S_oeis_a240583
#print axioms OMA.S_oeis_a240583.early_range
#print axioms OMA.S_oeis_a240583.later_range
#print axioms OMA.S_oeis_a240583.early_correction
#print axioms OMA.S_oeis_a240583.nextException_lower
