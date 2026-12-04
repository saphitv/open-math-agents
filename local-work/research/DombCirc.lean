import Mathlib

namespace DombCirc
open Matrix
variable {p : ℕ} [Fact p.Prime]
abbrev F (p : ℕ) := ZMod p
abbrev M (p : ℕ) [Fact p.Prime] := Matrix (F p) (F p) (F p)
def shift (t : F p) : M p := Matrix.of fun i j => if i = t+j then 1 else 0

theorem shift_mul (a b : F p) : shift a * shift b = shift (a+b) := by
  ext i j
  simp [shift,Matrix.mul_apply, mul_ite,add_assoc]

theorem shift_zero : shift (0 : F p) = 1 := by
  ext i j
  simp [shift,Matrix.one_apply]

theorem shift_pow (a : F p) (k : ℕ) : (shift a)^k = shift (k • a) := by
  induction k with
  | zero => simp [shift_zero]
  | succ k ih => rw [pow_succ,ih,shift_mul,succ_nsmul]

theorem charpower (s : Finset (F p)) (v : F p → F p) :
    (∑ i ∈ s, v i • shift i)^p = (∑ i ∈ s, v i) • (1 : M p) := by
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (Fact.out : p.Prime).ne_zero]
  | @insert a s ha ih =>
    have hc : Commute (v a • shift a) (∑ i ∈ s,v i • shift i) := by
      apply Commute.sum_right
      intro b _
      change _ * _ = _ * _
      simp only [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul,shift_mul]
      rw [add_comm a b,mul_comm (v a) (v b)]
    rw [Finset.sum_insert ha,Finset.sum_insert ha,add_pow_char_of_commute _ hc,ih,smul_pow,
      shift_pow, ZMod.pow_card, nsmul_eq_mul, ZMod.natCast_self, zero_mul,shift_zero,add_smul]

theorem det_circ (v : F p → F p) : (Matrix.circulant v).det = ∑ i, v i := by
  have e : Matrix.circulant v = ∑ i, v i • shift i := by
    ext i j
    simp [Matrix.circulant_apply,Matrix.sum_apply,shift,
      ← sub_eq_iff_eq_add,smul_eq_mul,mul_ite]
  have h := congrArg Matrix.det (charpower Finset.univ v)
  simpa [← e,Matrix.det_pow,Matrix.det_smul,ZMod.card,ZMod.pow_card] using h

#print axioms det_circ
end DombCirc
