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

namespace TwoQueues

theorem hit_residue {n d : ℕ} (hn : 0 < n) (hd : Nat.Coprime d n) (i : ℕ)
    (j : Fin n) : ∃ r : Fin n, (i + r.val * d) % n = j.val := by
  let visit (r : Fin n) : Fin n := ⟨(i + r.val * d) % n, Nat.mod_lt _ hn⟩
  have hinj : Function.Injective visit := by
    intro x y h
    have he : i + x.val * d ≡ i + y.val * d [MOD n] := congrArg Fin.val h
    have hxy := Nat.ModEq.cancel_right_of_coprime hd.symm (he.add_left_cancel' i)
    exact Fin.ext (by simpa only [Nat.ModEq, Nat.mod_eq_of_lt x.isLt,
      Nat.mod_eq_of_lt y.isLt] using hxy)
  obtain ⟨r, hr⟩ := Finite.surjective_of_injective hinj j
  exact ⟨r, congrArg Fin.val hr⟩

theorem trade_before {a d n i r : ℕ} (hi : i < d) (hda : d ≤ a) (hr : r+1 < n) :
    i + r*d < a*(n-1) := by
  calc
    i + r * d < d + r * d := Nat.add_lt_add_right hi _
    _ = d * (r + 1) := by ring
    _ ≤ a * (n - 1) := Nat.mul_le_mul hda (by omega)

end TwoQueues

namespace TwoQueues

open OMA.S_mo_510979
variable {a b : ℕ}

theorem visited_left (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (i : Fin a) (j : Fin (a+b)) :
    ∃ t ≤ a*(a+b-1), state ha hb t (leftBox ha b i.val) = j := by
  obtain ⟨r,hr⟩ := hit_residue (d := a) (by omega) (Nat.coprime_self_add_right.mpr hc) i.val j
  obtain ⟨r,rr⟩ := r
  cases r with
  | zero =>
    refine ⟨0,Nat.zero_le _,?_⟩
    apply Fin.ext
    change i.val % a = j.val
    have h := i.isLt
    simpa [Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (show i.val < a+b by omega)] using hr
  | succ r =>
    let s := i.val + r*a
    have hs : s < a*(a+b-1) := trade_before i.isLt (le_refl _) rr
    have box : leftBox ha b s = leftBox ha b i.val := by
      apply Fin.ext
      exact Nat.add_mul_mod_self_right i.val r a
    refine ⟨s+1,by omega,?_⟩
    rw [← box,step,Equiv.swap_apply_left]
    have h := (queues ha hb s).2 0 hb
    simp only [Nat.add_zero] at h
    rw [h]
    apply Fin.ext
    change (s+a)%(a+b) = j.val
    simpa [s,Nat.succ_mul,Nat.add_assoc] using hr

theorem visited_right (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) (hc : a.Coprime b)
    (i : Fin b) (j : Fin (a+b)) :
    ∃ t ≤ a*(a+b-1), state ha hb t (rightBox a hb i.val) = j := by
  obtain ⟨r,hr⟩ := hit_residue (d := b) (by omega) (Nat.coprime_add_self_right.mpr hc.symm) (a+i.val) j
  obtain ⟨r,rr⟩ := r
  cases r with
  | zero =>
    refine ⟨0,Nat.zero_le _,?_⟩
    apply Fin.ext
    change a + i.val % b = j.val
    have h := i.isLt
    simpa [Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (show a+i.val < a+b by omega)] using hr
  | succ r =>
    let s := i.val + r*b
    have hs : s < a*(a+b-1) := trade_before i.isLt hba rr
    have box : rightBox a hb s = rightBox a hb i.val := by
      apply Fin.ext
      exact congrArg (a+·) (Nat.add_mul_mod_self_right i.val r b)
    refine ⟨s+1,by omega,?_⟩
    rw [← box,step,Equiv.swap_apply_right]
    have h := (queues ha hb s).1 0 ha
    simp only [Nat.add_zero] at h
    rw [h]
    apply Fin.ext
    change s%(a+b) = j.val
    change (a+i.val+(r+1)*b)%(a+b)=j.val at hr
    rw [show a+i.val+(r+1)*b=s+(a+b) by dsimp [s]; ring, Nat.add_mod_right] at hr
    exact hr

theorem schedule_complete (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) (hc : a.Coprime b) :
    Complete (schedule ha hb (a*(a+b-1))) := by
  constructor
  · intro p hp
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hp
    exact apart ha hb _ _
  · intro i j
    have covered : ∃ t ≤ a*(a+b-1), state ha hb t i = j := by
      by_cases hi : i.val < a
      · let u : Fin a := ⟨i.val,hi⟩
        have hu : leftBox ha b u.val = i := Fin.ext (Nat.mod_eq_of_lt hi)
        simpa only [hu] using visited_left ha hb hc u j
      · let u : Fin b := ⟨i.val-a,by have := i.isLt; omega⟩
        have hu : rightBox a hb u.val = i := by
          apply Fin.ext
          change a + u.val % b = i.val
          rw [Nat.mod_eq_of_lt u.isLt]
          dsimp [u]
          omega
        simpa only [hu] using visited_right ha hb hba hc u j
    obtain ⟨t,ht,h⟩ := covered
    refine ⟨⟨t,by simpa [schedule] using Nat.lt_succ_of_le ht⟩,?_⟩
    exact (tokenAt_prefix ha hb ht i).trans h

end TwoQueues

namespace BoxTradeCounts

open OMA.S_mo_510979

def hits {n : ℕ} (i : Fin n) (w : List (Fin n × Fin n)) : ℕ :=
  w.countP (fun p => decide (p.1 = i ∨ p.2 = i))

private def arrivals {n : ℕ} (i : Fin n) (state : Fin n → Fin n) :
    List (Fin n × Fin n) → List (Fin n)
  | [] => []
  | p :: w =>
    let next := fun j => state (Equiv.swap p.1 p.2 j)
    if p.1 = i ∨ p.2 = i then next i :: arrivals i next w else arrivals i next w

private lemma length_arrivals {n : ℕ} (i : Fin n) (state : Fin n → Fin n)
    (w : List (Fin n × Fin n)) : (arrivals i state w).length = hits i w := by
  induction w generalizing state with
  | nil => rfl
  | cons p w ih =>
    by_cases h : p.1 = i ∨ p.2 = i <;>
      simp [arrivals, h, ih, hits, Nat.add_comm]

private lemma token_recorded {n : ℕ} (i : Fin n) (state : Fin n → Fin n)
    (w : List (Fin n × Fin n)) (t : ℕ) :
    let tok := ((w.take t).foldl (fun s p j => s (Equiv.swap p.1 p.2 j)) state) i
    tok = state i ∨ tok ∈ arrivals i state w := by
  induction w generalizing state t with
  | nil => simp
  | cons p w ih =>
    cases t with
    | zero => simp
    | succ t =>
      let next := fun j => state (Equiv.swap p.1 p.2 j)
      dsimp only [List.take_succ_cons, List.foldl_cons]
      rcases ih next t with hold | htail
      · rw [hold]
        by_cases h : p.1 = i ∨ p.2 = i
        · exact Or.inr (by simp [arrivals, h, next])
        · have h₁ : i ≠ p.1 := fun e => h (Or.inl e.symm)
          have h₂ : i ≠ p.2 := fun e => h (Or.inr e.symm)
          exact Or.inl (by simp [next, Equiv.swap_apply_of_ne_of_ne h₁ h₂])
      · right
        by_cases h : p.1 = i ∨ p.2 = i
        · simpa only [arrivals, if_pos h] using List.mem_cons_of_mem (next i) htail
        · simpa [arrivals, h, next] using htail

theorem hits_min {n : ℕ} (w : List (Fin n × Fin n)) (hw : Complete w) (i : Fin n) :
    n - 1 ≤ hits i w := by
  have cover : (Finset.univ : Finset (Fin n)) ⊆ (i :: arrivals i id w).toFinset := by
    intro j _
    obtain ⟨t, ht⟩ := hw.2 i j
    rcases token_recorded i id w t.val with h | h
    · change tokenAt w t.val i = i at h
      simp [← ht, h]
    · change tokenAt w t.val i ∈ arrivals i id w at h
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem i (ht ▸ h))
  have bound := (Finset.card_le_card cover).trans (List.toFinset_card_le _)
  simp only [Finset.card_univ, Fintype.card_fin, List.length_cons, length_arrivals] at bound
  omega

end BoxTradeCounts

namespace BoxTradeCounts
theorem sum_hits_le {n : ℕ} (w : List (Fin n × Fin n)) (S : Finset (Fin n))
    (hi : ∀ p ∈ w, ¬ (p.1 ∈ S ∧ p.2 ∈ S)) :
    (∑ i ∈ S, hits i w) ≤ w.length := by
  induction w with
  | nil => simp [hits]
  | cons p w ih =>
    have ht := ih (fun q hq => hi q (List.mem_cons_of_mem _ hq))
    have hp := hi p List.mem_cons_self
    obtain ⟨k, hk⟩ : ∃ k : Fin n, ∀ i ∈ S, p.1 = i ∨ p.2 = i → k = i := by
      by_cases h : p.1 ∈ S
      · refine ⟨p.1, ?_⟩
        rintro i hi (e | rfl)
        · exact e
        · exact (hp ⟨h, hi⟩).elim
      · refine ⟨p.2, ?_⟩
        rintro i hi (rfl | e)
        · exact (h hi).elim
        · exact e
    calc
      (∑ i ∈ S, hits i (p :: w)) ≤ ∑ i ∈ S, (hits i w + if k = i then 1 else 0) := by
        apply Finset.sum_le_sum
        intro i his
        by_cases e : p.1 = i ∨ p.2 = i
        · simp [hits, e, hk i his e]
        · simp [hits, e]
      _ = (∑ i ∈ S, hits i w) + (if k ∈ S then 1 else 0) := by
        simp [Finset.sum_add_distrib]
      _ ≤ (p :: w).length := by
        simp only [List.length_cons]
        split <;> omega

end BoxTradeCounts

namespace TwoQueues

open OMA.S_mo_510979 BoxTradeCounts

/-- Every trade has exactly one endpoint in the designated group. -/
def Crosses {n : ℕ} (S : Finset (Fin n)) (w : List (Fin n × Fin n)) : Prop :=
  ∀ p ∈ w, (p.1 ∈ S ↔ p.2 ∉ S)

theorem independent_lower {n : ℕ} (w : List (Fin n × Fin n)) (hw : Complete w)
    (S : Finset (Fin n)) (hi : ∀ p ∈ w, ¬ (p.1 ∈ S ∧ p.2 ∈ S)) :
    S.card * (n-1) ≤ w.length := by
  calc
    S.card * (n-1) = ∑ _i ∈ S, (n-1) := by simp
    _ ≤ ∑ i ∈ S, hits i w := Finset.sum_le_sum (fun i _ => hits_min w hw i)
    _ ≤ w.length := sum_hits_le w S hi

theorem cross_lower {n : ℕ} (w : List (Fin n × Fin n)) (hw : Complete w)
    (S : Finset (Fin n)) (hs : Crosses S w) :
    max S.card Sᶜ.card * (n-1) ≤ w.length := by
  have hS := independent_lower w hw S (fun p hp h => ((hs p hp).mp h.1) h.2)
  have hT := independent_lower w hw Sᶜ (by
    intro p hp h
    obtain ⟨hl,hr⟩ := h
    simp only [Finset.mem_compl] at hl hr
    exact hl ((hs p hp).mpr hr))
  rcases le_total S.card Sᶜ.card with h | h
  · simpa only [max_eq_right h] using hT
  · simpa only [max_eq_left h] using hS

def leftGroup (a b : ℕ) : Finset (Fin (a+b)) :=
  (Finset.univ : Finset (Fin a)).map (Fin.castAddEmb b)

theorem mem_leftGroup {a b : ℕ} (i : Fin (a+b)) : i ∈ leftGroup a b ↔ i.val < a := by
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
    exact j.isLt
  · intro h
    exact Finset.mem_map.mpr ⟨⟨i.val,h⟩,Finset.mem_univ _,Fin.ext rfl⟩

theorem schedule_crosses {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (L : ℕ) :
    Crosses (leftGroup a b) (schedule ha hb L) := by
  intro p hp
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hp
  rw [mem_leftGroup,mem_leftGroup]
  change t%a < a ↔ ¬ a+t%b < a
  exact iff_of_true (Nat.mod_lt t ha) (by omega)

/-- Exact minimum on the complete bipartite graph with coprime part sizes. -/
theorem coprime_groups_minimum {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a)
    (hc : a.Coprime b) :
    IsLeast {l : ℕ | ∃ w : List (Fin (a+b) × Fin (a+b)),
      w.length = l ∧ Complete w ∧ Crosses (leftGroup a b) w} (a*(a+b-1)) := by
  refine ⟨⟨schedule ha hb _,by simp [schedule],schedule_complete ha hb hba hc,schedule_crosses ha hb _⟩,?_⟩
  rintro l ⟨w,rfl,hw,hs⟩
  have h := independent_lower w hw (leftGroup a b) (fun p hp h => ((hs p hp).mp h.1) h.2)
  simpa [leftGroup] using h

/-- For odd size 2k+1, even choosing the partition freely costs k extra trades. -/
theorem odd_groups_minimum (k : ℕ) (hk : 0 < k) :
    IsLeast {l : ℕ | ∃ (w : List (Fin (k+1+k) × Fin (k+1+k))) (S : Finset (Fin (k+1+k))),
      w.length = l ∧ Complete w ∧ Crosses S w} ((k+1)*(2*k)) := by
  have width : k+1+k-1 = 2*k := by omega
  have cop : (k+1).Coprime k := Nat.coprime_self_add_left.mpr (by simp)
  obtain ⟨⟨w,wl,hw,hs⟩,_⟩ := coprime_groups_minimum (a := k+1) (b := k) (by omega) hk (by omega) cop
  refine ⟨⟨w,leftGroup (k+1) k,by simpa [width] using wl,hw,hs⟩,?_⟩
  rintro l ⟨v,S,rfl,hv,hs⟩
  have ht := cross_lower v hv S hs
  have sum := Finset.card_add_card_compl S
  simp only [Fintype.card_fin] at sum
  have hmax : k+1 ≤ max S.card Sᶜ.card := by omega
  simpa only [← width] using (Nat.mul_le_mul_right (k+1+k-1) hmax).trans ht

end TwoQueues
#print axioms TwoQueues.coprime_groups_minimum
#print axioms TwoQueues.odd_groups_minimum
