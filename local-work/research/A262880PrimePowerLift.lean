import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Logic.Equiv.Fin.Basic

namespace OMA.A262880PrimePowerLift

def form (b c u x y z : ℤ) : ℤ :=
  u ^ 2 + 8 * (x ^ 3 + b * y ^ 3 + c * z ^ 3)

def linear (b c u x y z U X Y Z : ℤ) : ℤ :=
  2*u*U + 24*(x^2*X + b*y^2*Y + c*z^2*Z)

/-- At the next digit above a positive power of p, the representation
congruence is exactly one linear equation in the four new digits. -/
theorem lift_iff_linear (p : ℕ) (m b c u x y z t e U X Y Z : ℤ)
    (hm : m ≠ 0) (hp : (p : ℤ) ∣ m) (ht : t = form b c u x y z + m * e) :
    m * (p : ℤ) ∣ form b c (u+m*U) (x+m*X) (y+m*Y) (z+m*Z) - t ↔
      ((linear b c u x y z U X Y Z - e : ℤ) : ZMod p) = 0 := by
  let R := U^2 + 8*(3*x*X^2 + m*X^3 + b*(3*y*Y^2 + m*Y^3) + c*(3*z*Z^2 + m*Z^3))
  have hsplit : form b c (u+m*U) (x+m*X) (y+m*Y) (z+m*Z) - t =
      m * (linear b c u x y z U X Y Z - e + m*R) := by
    rw [ht]
    dsimp [form, linear, R]
    ring
  have hm₀ : (m : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mpr hp
  rw [hsplit, mul_dvd_mul_iff_left hm, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_add, Int.cast_mul, hm₀, zero_mul, add_zero]

/-- A nonzero coefficient determines its digit uniquely from the other three. -/
def linearFiberEquiv {F : Type*} [Field F] (a b c d w : F) (ha : a ≠ 0) :
    {v : F × F × F × F // a*v.1 + b*v.2.1 + c*v.2.2.1 + d*v.2.2.2 = w} ≃
      F × F × F where
  toFun v := v.val.2
  invFun v := ⟨((w - (b*v.1 + c*v.2.1 + d*v.2.2))/a, v), by
    change a * ((w - (b*v.1 + c*v.2.1 + d*v.2.2))/a) + b*v.1 + c*v.2.1 + d*v.2.2 = w
    rw [mul_comm a, div_mul_cancel₀ _ ha]
    ring⟩
  left_inv v := by
    apply Subtype.ext
    apply Prod.ext
    · change (w - (b*v.val.2.1 + c*v.val.2.2.1 + d*v.val.2.2.2))/a = v.val.1
      apply (div_eq_iff ha).2
      linear_combination -v.property
    · rfl
  right_inv _ := rfl

private def cycleLinearFiber {F : Type*} [Field F] (a b c d w : F) :
    {v : F × F × F × F // a*v.1 + b*v.2.1 + c*v.2.2.1 + d*v.2.2.2 = w} ≃
      {v : F × F × F × F // b*v.1 + c*v.2.1 + d*v.2.2.1 + a*v.2.2.2 = w} where
  toFun v := ⟨(v.val.2.1, v.val.2.2.1, v.val.2.2.2, v.val.1), by linear_combination v.property⟩
  invFun v := ⟨(v.val.2.2.2, v.val.1, v.val.2.1, v.val.2.2.1), by linear_combination v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem finite_linear_fiber_card {p : ℕ} [Fact p.Prime] (a b c d w : ZMod p)
    (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) :
    Fintype.card {v : ZMod p × ZMod p × ZMod p × ZMod p //
      a*v.1 + b*v.2.1 + c*v.2.2.1 + d*v.2.2.2 = w} = p ^ 3 := by
  have first (a b c d : ZMod p) (ha : a ≠ 0) :
      Fintype.card {v : ZMod p × ZMod p × ZMod p × ZMod p //
        a*v.1 + b*v.2.1 + c*v.2.2.1 + d*v.2.2.2 = w} = p ^ 3 := by
    rw [Fintype.card_congr (linearFiberEquiv a b c d w ha)]
    simp only [Fintype.card_prod, ZMod.card]
    ring
  rcases h with ha | hb | hc | hd
  · exact first _ _ _ _ ha
  · rw [Fintype.card_congr (cycleLinearFiber a b c d w)]
    exact first _ _ _ _ hb
  · rw [Fintype.card_congr (cycleLinearFiber a b c d w),
      Fintype.card_congr (cycleLinearFiber b c d a w)]
    exact first _ _ _ _ hc
  · rw [Fintype.card_congr (cycleLinearFiber a b c d w),
      Fintype.card_congr (cycleLinearFiber b c d a w),
      Fintype.card_congr (cycleLinearFiber c d a b w)]
    exact first _ _ _ _ hd

private def lift (p : ℕ) (m b c u x y z t : ℤ) (v : ZMod p × ZMod p × ZMod p × ZMod p) : Prop :=
  m * (p : ℤ) ∣ form b c (u+m*v.1.val) (x+m*v.2.1.val)
    (y+m*v.2.2.1.val) (z+m*v.2.2.2.val) - t

private instance liftDecidable (p : ℕ) (m b c u x y z t : ℤ) :
    DecidablePred (lift p m b c u x y z t) :=
  fun _ => inferInstanceAs (Decidable (_ ∣ _))

private theorem lift_iff_affine {p : ℕ} [Fact p.Prime] (m b c u x y z t e : ℤ)
    (hm : m ≠ 0) (hp : (p : ℤ) ∣ m) (ht : t = form b c u x y z + m * e)
    (v : ZMod p × ZMod p × ZMod p × ZMod p) :
    lift p m b c u x y z t v ↔
      ((2*u : ℤ) : ZMod p)*v.1 + ((24*x^2 : ℤ) : ZMod p)*v.2.1 +
        ((24*b*y^2 : ℤ) : ZMod p)*v.2.2.1 + ((24*c*z^2 : ℤ) : ZMod p)*v.2.2.2 =
        (e : ZMod p) := by
  unfold lift
  rw [lift_iff_linear p m b c u x y z t e _ _ _ _ hm hp ht]
  simp only [linear, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    Int.cast_natCast, ZMod.natCast_zmod_val, sub_eq_zero]
  constructor <;> intro h <;> linear_combination h

/-- If any derivative is nonzero modulo p, exactly p^3 digit tuples
lift the solution one level. -/
theorem nonsingular_lift_count {p : ℕ} [Fact p.Prime] (m b c u x y z t e : ℤ)
    (hm : m ≠ 0) (hp : (p : ℤ) ∣ m) (ht : t = form b c u x y z + m * e)
    (hgrad : ((2*u : ℤ) : ZMod p) ≠ 0 ∨ ((24*x^2 : ℤ) : ZMod p) ≠ 0 ∨
      ((24*b*y^2 : ℤ) : ZMod p) ≠ 0 ∨ ((24*c*z^2 : ℤ) : ZMod p) ≠ 0) :
    Fintype.card {v // lift p m b c u x y z t v} = p ^ 3 := by
  rw [Fintype.card_congr (Equiv.subtypeEquivRight (lift_iff_affine m b c u x y z t e hm hp ht))]
  exact finite_linear_fiber_card _ _ _ _ _ hgrad

/-- If all derivatives vanish, either every digit tuple lifts or none does. -/
theorem singular_lift_count {p : ℕ} [Fact p.Prime] (m b c u x y z t e : ℤ)
    (hm : m ≠ 0) (hp : (p : ℤ) ∣ m) (ht : t = form b c u x y z + m * e)
    (hu : ((2*u : ℤ) : ZMod p) = 0) (hx : ((24*x^2 : ℤ) : ZMod p) = 0)
    (hy : ((24*b*y^2 : ℤ) : ZMod p) = 0) (hz : ((24*c*z^2 : ℤ) : ZMod p) = 0) :
    Fintype.card {v // lift p m b c u x y z t v} =
      if (e : ZMod p) = 0 then p ^ 4 else 0 := by
  have he (v : ZMod p × ZMod p × ZMod p × ZMod p) :
      lift p m b c u x y z t v ↔ (e : ZMod p) = 0 := by
    rw [lift_iff_affine m b c u x y z t e hm hp ht v, hu, hx, hy, hz]
    simp [eq_comm]
  rw [Fintype.card_congr (Equiv.subtypeEquivRight he)]
  by_cases hz' : (e : ZMod p) = 0
  · rw [if_pos hz']
    have htrue (v : ZMod p × ZMod p × ZMod p × ZMod p) : ((e : ZMod p) = 0) ↔ True :=
      iff_true_intro hz'
    rw [Fintype.card_congr (Equiv.subtypeEquivRight htrue), Fintype.card_subtype_true]
    simp only [Fintype.card_prod, ZMod.card]
    ring
  · rw [if_neg hz']
    have : IsEmpty {v : ZMod p × ZMod p × ZMod p × ZMod p // (e : ZMod p) = 0} :=
      ⟨fun v => hz' v.property⟩
    exact Fintype.card_eq_zero

/-- At a prime larger than 3 with unit weights, the only singular residue
tuple is the zero tuple. -/
theorem singular_residue_iff {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    (b c u x y z : ZMod p) (hb : b ≠ 0) (hc : c ≠ 0) :
    (2*u = 0 ∧ 24*x^2 = 0 ∧ 24*b*y^2 = 0 ∧ 24*c*z^2 = 0) ↔
      (u = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0) := by
  have hnz (k : ℕ) (hk : 0 < k) (hk' : k < p) : (k : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h => (not_le_of_gt hk') (Nat.le_of_dvd hk h)
  have h₂ : (2 : ZMod p) ≠ 0 := hnz 2 (by decide) (by omega)
  have h₃ : (3 : ZMod p) ≠ 0 := hnz 3 (by decide) hp
  have h₂₄ : (24 : ZMod p) ≠ 0 := by
    rw [show (24 : ZMod p) = 2 ^ 3 * 3 by ring]
    exact mul_ne_zero (pow_ne_zero _ h₂) h₃
  simp [mul_eq_zero, h₂, h₂₄, hb, hc]

abbrev Quad (A : Type) := A × A × A × A

private def digitEquiv (p m : ℕ) [NeZero p] : Fin m × ZMod p ≃ Fin (p*m) :=
  (Equiv.prodComm _ _).trans
    ((Equiv.prodCongr (ZMod.finEquiv p).symm.toEquiv (Equiv.refl _)).trans finProdFinEquiv)

private theorem digitEquiv_val (p m : ℕ) [NeZero p] (u : Fin m) (v : ZMod p) :
    (digitEquiv p m (u,v)).val = u.val + m*v.val := by
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ _ => rfl

private def groupQuads {A B : Type} : Quad A × Quad B ≃ Quad (A × B) where
  toFun u := ((u.1.1,u.2.1), (u.1.2.1,u.2.2.1), (u.1.2.2.1,u.2.2.2.1), (u.1.2.2.2,u.2.2.2.2))
  invFun u := ((u.1.1,u.2.1.1,u.2.2.1.1,u.2.2.2.1),
    (u.1.2,u.2.1.2,u.2.2.1.2,u.2.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

private def combineDigits (p m : ℕ) [NeZero p] :
    Quad (Fin m) × Quad (ZMod p) ≃ Quad (Fin (p*m)) :=
  groupQuads.trans ((digitEquiv p m).prodCongr
    ((digitEquiv p m).prodCongr ((digitEquiv p m).prodCongr (digitEquiv p m))))

private def quadForm {m : ℕ} (b c : ℤ) (v : Quad (Fin m)) : ℤ :=
  form b c v.1.val v.2.1.val v.2.2.1.val v.2.2.2.val

private def goodGradient (p : ℕ) (b c u x y z : ℤ) : Prop :=
    ((2*u : ℤ) : ZMod p) ≠ 0 ∨ ((24*x^2 : ℤ) : ZMod p) ≠ 0 ∨
      ((24*b*y^2 : ℤ) : ZMod p) ≠ 0 ∨ ((24*c*z^2 : ℤ) : ZMod p) ≠ 0

private def nonsingSolution (p m : ℕ) (b c t : ℤ) (v : Quad (Fin m)) : Prop :=
  ((m : ℤ) ∣ quadForm b c v - t) ∧ goodGradient p b c v.1.val v.2.1.val v.2.2.1.val v.2.2.2.val

private instance (p m : ℕ) [NeZero p] (b c t : ℤ) : DecidablePred (nonsingSolution p m b c t) :=
  fun _ => inferInstanceAs (Decidable ((_ ∣ _) ∧ (_ ≠ _ ∨ _ ≠ _ ∨ _ ≠ _ ∨ _ ≠ _)))

private theorem grad_unchanged {p : ℕ} (m b c u x y z U X Y Z : ℤ) (hm : (p : ℤ) ∣ m) :
    goodGradient p b c (u+m*U) (x+m*X) (y+m*Y) (z+m*Z) ↔
      goodGradient p b c u x y z := by
  have hzero : (m : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mpr hm
  simp only [goodGradient, Int.cast_add, Int.cast_mul, Int.cast_pow, hzero, zero_mul, add_zero]

private theorem mod_dvd_base (m b c u x y z U X Y Z t : ℤ)
    (h : m ∣ form b c (u+m*U) (x+m*X) (y+m*Y) (z+m*Z) - t) :
    m ∣ form b c u x y z - t := by
  obtain ⟨k,hk⟩ := h
  let R := U^2 + 8*(3*x*X^2 + m*X^3 + b*(3*y*Y^2 + m*Y^3) + c*(3*z*Z^2 + m*Z^3))
  refine ⟨k - linear b c u x y z U X Y Z - m*R, ?_⟩
  dsimp [R, form, linear] at hk ⊢
  linear_combination hk

private theorem high_solution_iff {p m : ℕ} [Fact p.Prime] (b c t : ℤ)
    (hm : (p : ℤ) ∣ (m : ℤ)) (uv : Quad (Fin m) × Quad (ZMod p)) :
    nonsingSolution p (p*m) b c t (combineDigits p m uv) ↔
      nonsingSolution p m b c t uv.1 ∧
        lift p m b c uv.1.1.val uv.1.2.1.val uv.1.2.2.1.val uv.1.2.2.2.val t uv.2 := by
  obtain ⟨v, d⟩ := uv
  have h₁ : (combineDigits p m (v,d)).1.val = v.1.val + m*d.1.val := digitEquiv_val p m _ _
  have h₂ : (combineDigits p m (v,d)).2.1.val = v.2.1.val + m*d.2.1.val := digitEquiv_val p m _ _
  have h₃ : (combineDigits p m (v,d)).2.2.1.val = v.2.2.1.val + m*d.2.2.1.val := digitEquiv_val p m _ _
  have h₄ : (combineDigits p m (v,d)).2.2.2.val = v.2.2.2.val + m*d.2.2.2.val := digitEquiv_val p m _ _
  simp only [nonsingSolution, quadForm, lift, h₁, h₂, h₃, h₄, Nat.cast_add, Nat.cast_mul]
  rw [mul_comm (p : ℤ) m, grad_unchanged _ _ _ _ _ _ _ _ _ _ _ hm]
  constructor
  · rintro ⟨hl, hg⟩
    refine ⟨⟨?_, hg⟩, hl⟩
    exact mod_dvd_base _ _ _ _ _ _ _ _ _ _ _ _ ((dvd_mul_right (m : ℤ) (p : ℤ)).trans hl)
  · rintro ⟨⟨_, hg⟩, hl⟩
    exact ⟨hl, hg⟩

private def sigmaSolutionEquiv {A B : Type} (P : A → Prop) (Q : A → B → Prop) :
    {v : A × B // P v.1 ∧ Q v.1 v.2} ≃ Σ u : {a // P a}, {b // Q u.val b} where
  toFun v := ⟨⟨v.val.1,v.property.1⟩,⟨v.val.2,v.property.2⟩⟩
  invFun v := ⟨(v.1.val,v.2.val),⟨v.1.property,v.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The entire nonsingular solution count grows by exactly p^3 each time
the modulus, a positive multiple of p, is multiplied by p. -/
theorem nonsingular_count_step {p m : ℕ} [Fact p.Prime] (b c t : ℤ)
    (hm₀ : m ≠ 0) (hm : (p : ℤ) ∣ (m : ℤ)) :
    Fintype.card {v // nonsingSolution p (p*m) b c t v} =
      Fintype.card {v // nonsingSolution p m b c t v} * p ^ 3 := by
  let P := nonsingSolution p m b c t
  let Q := fun (v : Quad (Fin m)) (d : Quad (ZMod p)) =>
    lift p m b c v.1.val v.2.1.val v.2.2.1.val v.2.2.2.val t d
  let eq := ((combineDigits p m).subtypeEquiv (fun v => (high_solution_iff b c t hm v).symm)).symm.trans
    (sigmaSolutionEquiv P Q)
  rw [Fintype.card_congr eq, Fintype.card_sigma]
  have hf (v : {v // P v}) : Fintype.card {d // Q v.val d} = p ^ 3 := by
    obtain ⟨k,hk⟩ := v.property.1
    refine nonsingular_lift_count _ _ _ _ _ _ _ _ (-k) (by exact_mod_cast hm₀) hm ?_ v.property.2
    change form b c v.val.1.val v.val.2.1.val v.val.2.2.1.val v.val.2.2.2.val - t = (m : ℤ)*k at hk
    linear_combination -hk
  simp only [hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, P]
  rfl

/-- Exact nonsingular solution count modulo p^(k+1), in terms of
the nonsingular solution count modulo p. -/
theorem nonsingular_count_pow {p : ℕ} [Fact p.Prime] (b c t : ℤ) (k : ℕ) :
    Fintype.card {v // nonsingSolution p (p^(k+1)) b c t v} =
      Fintype.card {v // nonsingSolution p p b c t v} * p ^ (3*k) := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, pow_zero, mul_one]
    exact congrArg (fun m : ℕ => Fintype.card {v // nonsingSolution p m b c t v}) (pow_one p)
  | succ k ih =>
    have hpos : p^(k+1) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    have hm : (p : ℤ) ∣ ((p^(k+1) : ℕ) : ℤ) := by
      rw [Nat.cast_pow, pow_succ]
      exact dvd_mul_left _ _
    rw [show p^(k+1+1) = p * p^(k+1) by rw [pow_succ, mul_comm],
      nonsingular_count_step b c t hpos hm, ih]
    rw [Nat.mul_succ, pow_add, mul_assoc]

#print axioms nonsingular_count_pow
#print axioms nonsingular_count_step
#print axioms nonsingular_lift_count
#print axioms singular_lift_count
#print axioms singular_residue_iff

end OMA.A262880PrimePowerLift
