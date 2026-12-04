import OMAStatements.S_mo_310646

namespace OMA.S_mo_310646

open Set

theorem eight_iff_levels (F : ℝ → ℝ) (P d : ℝ) (hF : Monotone F)
    (h0 : F 0 = 0) (ht : F (P+P) = 8*d) (hd : 0 < d) :
    Eight (fun a b => F b - F a) P d ↔
      F P = 4*d ∧ d ∈ bisectingLevels F P d ∧
      2*d ∈ bisectingLevels F P d ∧ 3*d ∈ bisectingLevels F P d := by
  constructor
  · rintro ⟨u, hu0, hu4, hu, steps⟩
    have s0 := steps 0
    have s1 := steps 1
    have s2 := steps 2
    have s3 := steps 3
    change F (u 1) - F (u 0) = d ∧ F (P + u 1) - F (P + u 0) = d at s0
    change F (u 2) - F (u 1) = d ∧ F (P + u 2) - F (P + u 1) = d at s1
    change F (u 3) - F (u 2) = d ∧ F (P + u 3) - F (P + u 2) = d at s2
    change F (u 4) - F (u 3) = d ∧ F (P + u 4) - F (P + u 3) = d at s3
    rw [hu0, h0, sub_zero, add_zero] at s0
    rw [hu4] at s3
    have hp : F P = 4*d := by linarith only [s0.1, s1.1, s2.1, s3.1]
    have interior (i : Fin 5) (hi : 0 < i) (hi' : i < 4) : u i ∈ Ioo 0 P := by
      rw [← hu0, ← hu4]
      exact ⟨hu hi, hu hi'⟩
    refine ⟨hp, ⟨u 1, interior 1 (by decide) (by decide), s0.1, ?_⟩,
      ⟨u 2, interior 2 (by decide) (by decide), ?_, ?_⟩,
      ⟨u 3, interior 3 (by decide) (by decide), ?_, ?_⟩⟩
    all_goals linarith only [hp, s0.1, s0.2, s1.1, s1.2, s2.1, s2.2]
  · rintro ⟨hp, ⟨x, hx, fx, bx⟩, ⟨y, _, fy, by'⟩, ⟨z, hz, fz, bz⟩⟩
    have hxy : x < y := hF.reflect_lt (by linarith only [fx, fy, hd])
    have hyz : y < z := hF.reflect_lt (by linarith only [fy, fz, hd])
    refine ⟨![0, x, y, z, P], rfl, rfl, Fin.strictMono_iff_lt_succ.mpr ?_, ?_⟩
    · intro i
      fin_cases i
      · exact hx.1
      · exact hxy
      · exact hyz
      · exact hz.2
    · intro i
      fin_cases i
      · change F x - F 0 = d ∧ F (P + x) - F (P + 0) = d
        rw [add_zero]
        constructor <;> linarith only [h0, fx, bx, hp]
      · change F y - F x = d ∧ F (P + y) - F (P + x) = d
        constructor <;> linarith only [fx, fy, bx, by']
      · change F z - F y = d ∧ F (P + z) - F (P + y) = d
        constructor <;> linarith only [fy, fz, by', bz]
      · change F P - F z = d ∧ F (P + P) - F (P + z) = d
        constructor <;> linarith only [hp, fz, ht, bz]

end OMA.S_mo_310646
