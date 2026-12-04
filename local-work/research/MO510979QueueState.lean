import OMAStatements.S_mo_510979
import Mathlib

/-!
# Token trading between two groups

Consider two queues of boxes of coprime sizes `a ≥ b > 0`. At trade `t`, exchange
the tokens in box `t % a` of the first group and box `t % b` of the second.
If both queue heads then move to their respective tails, the concatenated list
of tokens rotates by one place. Thus each box sees labels in an arithmetic
progression modulo `a+b`. Coprimality makes every label occur.

This takes exactly `a*(a+b-1)` trades. Every box in the larger group needs at
least `a+b-1` trades, and each cross-group trade reaches exactly one such box.
For `2k+1` boxes, even with a free choice of partition the exact cross-group
minimum is `2*k*(k+1)`. This costs `k` more trades than the unrestricted
counting lower bound. The unrestricted odd-size conjecture remains open.

All visits and legality conditions use the project's original
`OMA.S_mo_510979.Complete` predicate.
-/

namespace TwoQueues
open OMA.S_mo_510979

variable {a b : ℕ}

def leftBox (ha : 0 < a) (b t : ℕ) : Fin (a+b) :=
  ⟨t % a, by have := Nat.mod_lt t ha; omega⟩

def rightBox (a : ℕ) (hb : 0 < b) (t : ℕ) : Fin (a+b) :=
  ⟨a + t % b, by have := Nat.mod_lt t hb; omega⟩

def label (ha : 0 < a) (b t : ℕ) : Fin (a+b) :=
  ⟨t % (a+b), Nat.mod_lt _ (by omega)⟩

theorem apart (ha : 0 < a) (hb : 0 < b) (s t : ℕ) :
    leftBox ha b s ≠ rightBox a hb t := by
  intro he
  have hh := congrArg Fin.val he
  change s % a = a + t % b at hh
  have := Nat.mod_lt s ha
  omega

private theorem mod_step_ne {d t h : ℕ} (hh : 0 < h) (hd : h < d) :
    (t+h)%d ≠ t%d := by
  intro eqn
  have hm : t+h ≡ t+0 [MOD d] := by simpa [Nat.ModEq] using eqn
  have hz := Nat.ModEq.add_left_cancel' t hm
  change h%d = 0%d at hz
  simp [Nat.mod_eq_of_lt hd] at hz
  omega

def pairAt (ha : 0 < a) (hb : 0 < b) (t : ℕ) : Fin (a+b) × Fin (a+b) :=
  (leftBox ha b t,rightBox a hb t)

def schedule (ha : 0 < a) (hb : 0 < b) (t : ℕ) :=
  (List.range t).map (pairAt ha hb)

def state (ha : 0 < a) (hb : 0 < b) (t : ℕ) : Fin (a+b) → Fin (a+b) :=
  (schedule ha hb t).foldl (fun st p i => st (Equiv.swap p.1 p.2 i)) id

theorem step (ha : 0 < a) (hb : 0 < b) (t : ℕ) (i : Fin (a+b)) :
    state ha hb (t+1) i =
    state ha hb t (Equiv.swap (leftBox ha b t) (rightBox a hb t) i) := by
  simp [state,schedule,List.range_succ,List.foldl_append,pairAt]

theorem queues (ha : 0 < a) (hb : 0 < b) (t : ℕ) :
    (∀ h < a, state ha hb t (leftBox ha b (t+h)) = label ha b (t+h)) ∧
    (∀ h < b, state ha hb t (rightBox a hb (t+h)) = label ha b (t+a+h)) := by
  induction t with
  | zero =>
    constructor
    · intro h hh
      apply Fin.ext
      change (0+h)%a = (0+h)%(a+b)
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    · intro h hh
      apply Fin.ext
      change a+(0+h)%b = (0+a+h)%(a+b)
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  | succ t ih =>
    obtain ⟨hl,hr⟩ := ih
    constructor
    · intro h hh
      rw [step]
      by_cases last : h+1 = a
      · have e : leftBox ha b (t+1+h) = leftBox ha b t := by
          apply Fin.ext
          change (t+1+h)%a = t%a
          rw [show t+1+h=t+a by omega,Nat.add_mod_right]
        rw [e,Equiv.swap_apply_left]
        simpa [show t+1+h=t+a by omega] using hr 0 hb
      · have e : leftBox ha b (t+1+h) ≠ leftBox ha b t := by
          intro eqn
          have vv := congrArg Fin.val eqn
          change (t+1+h)%a = t%a at vv
          exact mod_step_ne (d := a) (t := t) (h := 1+h) (by omega) (by omega) (by simpa [Nat.add_assoc] using vv)
        rw [Equiv.swap_apply_of_ne_of_ne e (apart ha hb _ _)]
        simpa [Nat.add_assoc] using hl (1+h) (by omega)
    · intro h hh
      rw [step]
      by_cases last : h+1 = b
      · have e : rightBox a hb (t+1+h) = rightBox a hb t := by
          apply Fin.ext
          change a+(t+1+h)%b = a+t%b
          rw [show t+1+h=t+b by omega,Nat.add_mod_right]
        rw [e,Equiv.swap_apply_right]
        have eqLab : label ha b (t+1+a+h) = label ha b t := by
          apply Fin.ext
          change (t+1+a+h)%(a+b) = t%(a+b)
          rw [show t+1+a+h=t+(a+b) by omega,Nat.add_mod_right]
        rw [eqLab]
        simpa using hl 0 ha
      · have e : rightBox a hb (t+1+h) ≠ rightBox a hb t := by
          intro eqn
          have vv := congrArg Fin.val eqn
          change a+(t+1+h)%b = a+t%b at vv
          exact mod_step_ne (d := b) (t := t) (h := 1+h) (by omega) (by omega) (by simpa [Nat.add_assoc] using (Nat.add_left_cancel vv))
        rw [Equiv.swap_apply_of_ne_of_ne (apart ha hb _ _).symm e]
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hr (1+h) (by omega)

theorem tokenAt_prefix (ha : 0 < a) (hb : 0 < b) {L t : ℕ} (ht : t ≤ L) (i : Fin (a+b)) :
    tokenAt (schedule ha hb L) t i = state ha hb t i := by
  simp only [tokenAt,state,schedule,← List.map_take,List.take_range,Nat.min_eq_left ht]

end TwoQueues
