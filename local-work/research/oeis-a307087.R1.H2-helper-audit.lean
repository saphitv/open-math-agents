import OMAReductions.R_oeis_a307087_R1

namespace OMA.A307087Partial

open OMA.S_oeis_a307087 Filter

/-- Verify a transition by giving its quotient and its remainder. -/
private lemma step_of_division {a b c : ℕ} (q : ℕ)
    (heq : b * a = c + (b + a + 1) * q) (hlt : c < b + a + 1) :
    step (a, b) = (b, c) := by
  apply Prod.ext
  · rfl
  change b * a % (b + a + 1) = c
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem family_one (t : ℕ) :
    step^[5] (3 * (4563 * t + 1307), 6 * (4563 * t + 1307)) = (0, 0) := by
  have h₁ : step (3 * (4563 * t + 1307), 6 * (4563 * t + 1307)) =
      (6 * (4563 * t + 1307), 31941 * t + 9150) := by
    apply step_of_division (9126 * t + 2613)
    · ring
    · omega
  have h₂ : step (6 * (4563 * t + 1307), 31941 * t + 9150) =
      (31941 * t + 9150, 34398 * t + 9854) := by
    apply step_of_division (14742 * t + 4222)
    · ring
    · omega
  have h₃ : step (31941 * t + 9150, 34398 * t + 9854) =
      (34398 * t + 9854, 15288 * t + 4380) := by
    apply step_of_division (16562 * t + 4744)
    · ring
    · omega
  have h₄ : step (34398 * t + 9854, 15288 * t + 4380) =
      (15288 * t + 4380, 0) := by
    apply step_of_division (10584 * t + 3032)
    · ring
    · omega
  change step (step (step (step (step _)))) = _
  rw [h₁, h₂, h₃, h₄]
  simp [step]

theorem family_two (t : ℕ) :
    step^[6] (3 * (3978 * t + 1673), 6 * (3978 * t + 1673)) = (0, 0) := by
  have h₁ : step (3 * (3978 * t + 1673), 6 * (3978 * t + 1673)) =
      (6 * (3978 * t + 1673), 27846 * t + 11712) := by
    apply step_of_division (7956 * t + 3345)
    · ring
    · omega
  have h₂ : step (6 * (3978 * t + 1673), 27846 * t + 11712) =
      (27846 * t + 11712, 2142 * t + 901) := by
    apply step_of_division (12852 * t + 5405)
    · ring
    · omega
  have h₃ : step (27846 * t + 11712, 2142 * t + 901) =
      (2142 * t + 901, 17136 * t + 7208) := by
    apply step_of_division (1989 * t + 836)
    · ring
    · omega
  have h₄ : step (2142 * t + 901, 17136 * t + 7208) =
      (17136 * t + 7208, 15232 * t + 6408) := by
    apply step_of_division (1904 * t + 800)
    · ring
    · omega
  have h₅ : step (17136 * t + 7208, 15232 * t + 6408) =
      (15232 * t + 6408, 0) := by
    apply step_of_division (8064 * t + 3392)
    · ring
    · omega
  change step (step (step (step (step (step _))))) = _
  rw [h₁, h₂, h₃, h₄, h₅]
  simp [step]

theorem even_diagonal (t : ℕ) :
    step^[3] (3 * (26 * t + 22), 6 * (26 * t + 22)) =
      (14 * t + 12, 14 * t + 12) := by
  have h₁ : step (3 * (26 * t + 22), 6 * (26 * t + 22)) =
      (6 * (26 * t + 22), 182 * t + 155) := by
    apply step_of_division (52 * t + 43)
    · ring
    · omega
  have h₂ : step (6 * (26 * t + 22), 182 * t + 155) =
      (182 * t + 155, 14 * t + 12) := by
    apply step_of_division (84 * t + 71)
    · ring
    · omega
  have h₃ : step (182 * t + 155, 14 * t + 12) =
      (14 * t + 12, 14 * t + 12) := by
    apply step_of_division (13 * t + 11)
    · ring
    · omega
  change step (step (step _)) = _
  rw [h₁, h₂, h₃]

private lemma step_preserves_even_coordinate {p : ℕ × ℕ}
    (hp : p.1 % 2 = 0 ∨ p.2 % 2 = 0) :
    (step p).1 % 2 = 0 ∨ (step p).2 % 2 = 0 := by
  rcases p with ⟨a, b⟩
  change a % 2 = 0 ∨ b % 2 = 0 at hp
  change b % 2 = 0 ∨ b * a % (b + a + 1) % 2 = 0
  by_cases hb : b % 2 = 0
  · exact Or.inl hb
  have ha := hp.resolve_right hb
  have hd : 2 ∣ b + a + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  right
  rw [Nat.mod_mod_of_dvd _ hd, Nat.mul_mod, ha, Nat.mul_zero, Nat.zero_mod]

/-- Every iterate from an H2 seed has at least one even coordinate. -/
theorem even_coordinate (s j : ℕ) :
    let u := step^[j] (3 * s, 6 * s)
    u.1 % 2 = 0 ∨ u.2 % 2 = 0 := by
  dsimp only
  induction j with
  | zero =>
      right
      change 6 * s % 2 = 0
      omega
  | succ j hj =>
      rw [Function.iterate_succ_apply']
      exact step_preserves_even_coordinate hj

/-- A branch of H2 reaches a strictly smaller seed of the same form. -/
theorem smaller_seed (t : ℕ) :
    step^[4] (3 * (21450 * t + 17153), 6 * (21450 * t + 17153)) =
      (3 * (10384 * t + 8304), 6 * (10384 * t + 8304)) ∧
    10384 * t + 8304 < 21450 * t + 17153 := by
  have h₁ : step (3 * (21450 * t + 17153), 6 * (21450 * t + 17153)) =
      (6 * (21450 * t + 17153), 150150 * t + 120072) := by
    apply step_of_division (42900 * t + 34305)
    · ring
    · omega
  have h₂ : step (6 * (21450 * t + 17153), 150150 * t + 120072) =
      (150150 * t + 120072, 97350 * t + 77849) := by
    apply step_of_division (69300 * t + 55417)
    · ring
    · omega
  have h₃ : step (150150 * t + 120072, 97350 * t + 77849) =
      (97350 * t + 77849, 3 * (10384 * t + 8304)) := by
    apply step_of_division (59059 * t + 47228)
    · ring
    · omega
  have h₄ : step (97350 * t + 77849, 3 * (10384 * t + 8304)) =
      (3 * (10384 * t + 8304), 6 * (10384 * t + 8304)) := by
    apply step_of_division (23600 * t + 18872)
    · ring
    · omega
  refine ⟨?_, by omega⟩
  change step (step (step (step _))) = _
  rw [h₁, h₂, h₃, h₄]

theorem bounded_returns_of_zero {u : ℕ × ℕ} {i : ℕ} (hi : step^[i] u = (0, 0)) :
    ∃ᶠ j : ℕ in atTop, (step^[j] u).1 + (step^[j] u).2 ≤ 0 := by
  have fixed (n : ℕ) : step^[n] (0, 0) = (0, 0) := by
    induction n with
    | zero => rfl
    | succ n ih => simp [Function.iterate_succ_apply', ih, step]
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop i] with j hj
  have heq : step^[j] u = (0, 0) := by
    conv_lhs => rw [← Nat.sub_add_cancel hj]
    rw [Function.iterate_add_apply, hi, fixed]
  simp [heq]

end OMA.A307087Partial

#print axioms OMA.A307087Partial.family_one

#print axioms OMA.A307087Partial.family_two

#print axioms OMA.A307087Partial.even_diagonal

#print axioms OMA.A307087Partial.even_coordinate

#print axioms OMA.A307087Partial.smaller_seed

#print axioms OMA.A307087Partial.bounded_returns_of_zero
