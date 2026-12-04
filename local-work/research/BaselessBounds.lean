import Mathlib

/-! Small digit fixed points and excluded record indices for OEIS A334917. -/

namespace OMA.S_oeis_a334917

def digitEval (b k : ℕ) : ℕ := (Nat.digits b k).reverse.foldl (fun s d => (s+d)*d) 0
open Classical in
noncomputable def A334916 (n : ℕ) : ℕ :=
  if h : 2 ≤ n ∧ ∃ k, 1 < k ∧ digitEval n k = k then Nat.find h.2 else 0
def IsRecord (n : ℕ) : Prop := 0 < A334916 n ∧ ∀ m < n, A334916 m < A334916 n

theorem below_base {b x : ℕ} (hx : 1<x) (xb : x<b) : digitEval b x ≠ x := by
  rw [digitEval,Nat.digits_of_lt b x (by omega) xb]
  simp
  nlinarith

theorem leading_one {b d : ℕ} (hb : 1<b) (hd : d<b) :
    digitEval b (b+d) = b+d ↔ d^2=b := by
  have e : b+d=d+b*1 := by omega
  rw [digitEval,e,Nat.digits_add b hb d 1 hd (Or.inr one_ne_zero),
    Nat.digits_of_lt b 1 one_ne_zero hb]
  simp
  constructor <;> intro h <;> nlinarith

theorem small_fixed {b x : ℕ} (hb : 1<b) (hx : 1<x) (hsmall : x<2*b) :
    digitEval b x = x ↔ ∃ d, d^2=b ∧ x=b+d := by
  constructor
  · intro h
    have hbx : b≤x := by by_contra! lt; exact below_base hx lt h
    let d := x-b
    have e : x=b+d := by dsimp [d]; omega
    refine ⟨d,?_,e⟩
    exact (leading_one hb (by dsimp [d]; omega)).mp (e ▸ h)
  · rintro ⟨d,hd,rfl⟩
    exact (leading_one hb (by omega)).mpr hd

theorem positive_spec {b : ℕ} (h : 0<A334916 b) :
    1<A334916 b ∧ digitEval b (A334916 b)=A334916 b := by
  classical
  unfold A334916 at *
  split <;> rename_i H
  · exact Nat.find_spec H.2
  · rw [dif_neg H] at h; omega

theorem square_formula (d : ℕ) (hd : 2≤d) : A334916 (d^2)=d^2+d := by
  classical
  let b := d^2
  have db : d<b := by dsimp [b]; nlinarith
  have hb : 1<b := by omega
  have key : 1<b+d ∧ digitEval b (b+d)=b+d :=
    ⟨by omega,(leading_one hb db).mpr rfl⟩
  have H : 2≤b ∧ ∃ k, 1<k ∧ digitEval b k=k := ⟨hb,_,key⟩
  change A334916 b = _
  rw [A334916,dif_pos H]
  have le := Nat.find_min' H.2 key
  obtain ⟨k,hk,e⟩ := (small_fixed hb (Nat.find_spec H.2).1 (by omega)).mp (Nat.find_spec H.2).2
  have same : k=d := by simpa only [b,Nat.pow_left_inj (by decide : 2≠0)] using hk
  simpa only [same] using e

/-- The previous nonsquare base already has a higher or equal record value whenever
it has a solution. Thus no square beyond the starting base 4 can be a record
under the catalogue's positivity hypothesis. -/
theorem square_not_record (d : ℕ) (hd : 3≤d) (pos : 0<A334916 (d^2-1)) :
    ¬ IsRecord (d^2) := by
  let b := d^2-1
  have nine : 9 ≤ d^2 := by nlinarith
  have hb : 1<b := by dsimp [b]; omega
  have succ : b+1=d^2 := by dsimp [b]; omega
  have ns : ∀ k : ℕ, k^2≠b := by
    intro k h
    by_cases e : k<d
    · have bound : k+1≤d := by omega
      have := Nat.pow_le_pow_left bound 2
      nlinarith
    · have := Nat.pow_le_pow_left (by omega : d≤k) 2
      omega
  obtain ⟨gt,fix⟩ := positive_spec pos
  have lb : 2*b≤A334916 b := by
    by_contra! bad
    obtain ⟨k,h,_⟩ := (small_fixed hb gt bad).mp fix
    exact ns k h
  intro h
  have cmp := h.2 b (by omega)
  rw [square_formula d (by omega)] at cmp
  have sq : d+2 ≤ d^2 := by nlinarith
  omega

#print axioms square_formula
#print axioms square_not_record
theorem fold_bound {c : ℕ} (hc : 2≤c) (ds : List ℕ) (hds : ∀ d ∈ ds, d≤c) (a : ℕ) :
    ds.foldl (fun s d => (s+d)*d) a + 2*c ≤ (a+2*c)*c^ds.length := by
  induction ds generalizing a with
  | nil => simp
  | cons d ds ih =>
    have hd := hds d (by simp)
    have step : (a+d)*d+2*c ≤ (a+2*c)*c := by
      have h := Nat.mul_le_mul (Nat.add_le_add_left hd a) hd
      have two := Nat.mul_le_mul_right c hc
      nlinarith
    calc
      _ ≤ ((a+d)*d+2*c)*c^ds.length := ih (fun x hx => hds x (by simp [hx])) _
      _ ≤ ((a+2*c)*c)*c^ds.length := Nat.mul_le_mul_right _ step
      _ = _ := by simp [pow_succ]; ring

theorem block (c : ℕ) (hc : 0<c) : 2*c^c ≤ (c+1)^c := by
  have bin (m : ℕ) : (c+m)*c^m ≤ c*(c+1)^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h := Nat.mul_le_mul_right (c+1) ih
      simp only [pow_succ]
      nlinarith [Nat.zero_le (m*c^m)]
  apply Nat.le_of_mul_le_mul_left _ hc
  simpa only [← two_mul, mul_assoc, mul_left_comm, mul_comm] using bin c

/-- An explicit finite length bound. Each block of b-1 digits doubles the gap
between the two exponential growth rates. -/
theorem length_bound {b x : ℕ} (hb : 3≤b) (hx : 1<x) (fix : digitEval b x=x) :
    (b.digits x).length < (b-1)*(Nat.log 2 (2*b*(b-1))+1) := by
  let c := b-1
  let n := (b.digits x).length
  let j := Nat.log 2 (2*b*c)+1
  have hc : 2≤c := by dsimp [c]; omega
  have succ : c+1=b := by dsimp [c]; omega
  have bound := fold_bound hc (b.digits x).reverse (by
    intro d h
    have := Nat.digits_lt_base (by omega : 1<b) (List.mem_reverse.mp h)
    dsimp [c]; omega) 0
  change (b.digits x).reverse.foldl _ 0=x at fix
  simp only [fix,zero_add,List.length_reverse] at bound
  have lower := Nat.base_pow_length_digits_le b x (by omega) (by omega)
  have upper : b^n ≤ (2*b*c)*c^n := by
    calc
      _ ≤ b*x := lower
      _ ≤ b*((2*c)*c^n) := Nat.mul_le_mul_left b (by change x≤(2*c)*c^(b.digits x).length; omega)
      _ = _ := by ring
  by_contra! long
  have part : c*j≤n := long
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le part
  have dbl : 2*c^c ≤ b^c := succ ▸ block c (by omega)
  have growth : 2^j*c^n ≤ b^n := by
    rw [hr,pow_add c (c*j) r,pow_add b (c*j) r,pow_mul c c j,pow_mul b c j,← mul_assoc,← mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left dbl _) (Nat.pow_le_pow_left (by omega) _)
  have strict : 2*b*c<2^j := Nat.lt_pow_succ_log_self (by decide) _
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right strict (pow_pos (by omega : 0<c) n)))
    (growth.trans upper)

/-- For b≥3 the existence test is a finite search with a bound depending only on b. -/
theorem finite_search {b : ℕ} (hb : 3≤b) :
    (∃ x, 1<x ∧ digitEval b x=x) ↔
    ∃ x < b^((b-1)*(Nat.log 2 (2*b*(b-1))+1)), 1<x ∧ digitEval b x=x := by
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨x,(Nat.lt_base_pow_length_digits (by omega : 1<b)).trans_le
      (Nat.pow_le_pow_right (by omega) (length_bound hb hx h).le),hx,h⟩
  · rintro ⟨x,_,hx,h⟩; exact ⟨x,hx,h⟩

#print axioms finite_search
end OMA.S_oeis_a334917
