import Mathlib

namespace OMA.A262880Local

/-- Lift an odd-prime unit square root while keeping the other summands fixed. -/
theorem odd_prime_square_lift (p u c n : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hu : Nat.Coprime u p) (h : Nat.ModEq p (u^2+c) n) (k : ℕ) :
    ∃ v : ℕ, Nat.Coprime v p ∧ Nat.ModEq (p^k) (v^2+c) n := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  have hpos : ∀ j, ∃ v : ℕ, Nat.Coprime v p ∧ Nat.ModEq (p^(j+1)) (v^2+c) n := by
    intro j
    induction j with
    | zero => exact ⟨u, hu, by simpa using h⟩
    | succ j ih =>
      obtain ⟨v, hv, he⟩ := ih
      obtain ⟨a, ha⟩ := Nat.modEq_iff_dvd.mp he
      let d := p ^ (j+1)
      have hd₀ : (d : ZMod p) = 0 := by
        simp [d, pow_succ]
      have hv₀ : (v : ZMod p) ≠ 0 := fun h₀ =>
        hp.coprime_iff_not_dvd.mp hv.symm ((ZMod.natCast_eq_zero_iff v p).mp h₀)
      have htwo : (2 : ZMod p) ≠ 0 := by
        change ((2 : ℕ) : ZMod p) ≠ 0
        rw [ne_eq, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hp Nat.prime_two]
        exact hp2
      let r := (a : ZMod p) / (2*(v : ZMod p))
      let t : ℕ := r.val
      have ht : (t : ZMod p) = r := ZMod.natCast_zmod_val r
      have hm : (2 : ZMod p)*(v : ZMod p)*(t : ZMod p) = (a : ZMod p) := by
        rw [ht, mul_comm]
        exact div_mul_cancel₀ _ (mul_ne_zero htwo hv₀)
      have herr : ((a - 2*(v : ℤ)*(t : ℤ) : ℤ) : ZMod p) = 0 := by
        push_cast
        rw [hm, sub_self]
      obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp herr
      have hnew : Nat.Coprime (v+d*t) p := by
        rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, ← ZMod.natCast_eq_zero_iff]
        push_cast
        simpa [hd₀] using hv₀
      refine ⟨v+d*t, hnew, Nat.modEq_iff_dvd.mpr ⟨b - (p:ℤ)^j*(t:ℤ)^2, ?_⟩⟩
      have hnext : p ^ (j+1+1) = d*p := by rfl
      rw [hnext]
      have hd : (d : ℤ) = (p:ℤ)^j * (p:ℤ) := by simp [d, pow_succ]
      have ha' : (n:ℤ) - ((v:ℤ)^2 + (c:ℤ)) = (d:ℤ)*a := by
        dsimp [d]
        push_cast at ha ⊢
        exact ha
      push_cast
      linear_combination ha' + (d:ℤ)*hb - (d:ℤ)*(t:ℤ)^2*hd
  cases k with
  | zero => exact ⟨u, hu, by simp [Nat.ModEq, Nat.mod_one]⟩
  | succ k => exact hpos k

#print axioms odd_prime_square_lift
end OMA.A262880Local
