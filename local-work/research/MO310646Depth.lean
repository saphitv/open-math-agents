import OMAStatements.S_mo_310646

namespace OMA.S_mo_310646

/-- Each half-turn contains between three and five equal sectors' worth of area. -/
theorem eight_depth (F : ℝ → ℝ) (P d : ℝ) (hF : Monotone F) (h0 : F 0 = 0)
    (h : Eight (fun a b => F b - F a) P d) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ P) :
    3*d ≤ F (P+t) - F t ∧ F (P+t) - F t ≤ 5*d := by
  obtain ⟨u, hu0, hu4, _, hstep⟩ := h
  have first : ∀ i : Fin 5, F (u i) = (i.val : ℝ) * d := by
    intro i
    induction i using Fin.induction with
    | zero => simp [hu0, h0]
    | succ i ih =>
      have hi := (hstep i).1
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add_one] at ih ⊢
      dsimp only at hi
      linarith
  have hP : F P = 4*d := by simpa [hu4] using first 4
  have second : ∀ i : Fin 5, F (P + u i) = (4 + (i.val : ℝ)) * d := by
    intro i
    induction i using Fin.induction with
    | zero => simp [hu0, hP]
    | succ i ih =>
      have hi := (hstep i).2
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add_one] at ih ⊢
      dsimp only at hi
      linarith
  have bounds : ∃ i : Fin 4, u i.castSucc ≤ t ∧ t ≤ u i.succ := by
    rcases le_total t (u 1) with h1 | h1
    · exact ⟨0, hu0.le.trans ht, h1⟩
    rcases le_total t (u 2) with h2 | h2
    · exact ⟨1, h1, h2⟩
    rcases le_total t (u 3) with h3 | h3
    · exact ⟨2, h2, h3⟩
    · exact ⟨3, h3, ht'.trans hu4.ge⟩
  obtain ⟨i, hlo, hhi⟩ := bounds
  have lo := sub_le_sub (hF (add_le_add_right hlo P)) (hF hhi)
  have hi := sub_le_sub (hF (add_le_add_right hhi P)) (hF hlo)
  simp only [first, second, Fin.val_castSucc, Fin.val_succ, Nat.cast_add_one] at lo hi
  constructor <;> linarith

end OMA.S_mo_310646
