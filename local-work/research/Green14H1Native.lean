import OMAReductions.R_Green14_W_3_14_R3

/-!
The published Green14.W_3_14 proof used reduction R1.
https://lefttosolve.com/p/Green14.W_3_14
https://github.com/lefttosolve2/open-math-agents/pull/4039

Using the parent theorem through the R1 proof tree avoids a cycle with R3.H1.
The theorem below takes the parent equality as a parameter. In an environment
with the assembled R1 proof, pass
`OMA.R_Green14_W_3_14_R1.main h₁ h₂ h₃` for that parameter.

The progression extraction lemma is adapted from the Apache-2.0 proof in
reductions/Green14.W_3_14.R3.lean, following the corresponding R1 lemma.
-/

open Set Green14

namespace OMA.Green14H1Bridge

private lemma extract_progression {N k : ℕ} (hk : 2 ≤ k) (q : ℕ → Fin 2) (col : Fin 2)
    (h : ∃ s : Finset (Icc 1 N), ({(x : ℕ) | x ∈ s}).IsAPOfLength k ∧
      ∀ x ∈ s, q (x.val-1) = col) :
    ∃ a d : Fin N, 0 < d.val ∧ a.val + (k-1)*d.val < N ∧
      ∀ i : Fin k, q (a.val + i.val*d.val) = col := by
  obtain ⟨s,⟨a,d,hcard,hset⟩,hc⟩ := h
  have term (i : ℕ) (hi : i < k) :
      ∃ x ∈ s, (x : ℕ) = a + i*d := by
    change a + i*d ∈ ({(x : ℕ) | x ∈ s} : Set ℕ)
    rw [hset]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  obtain ⟨x₀, -, hx₀⟩ := term 0 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero] at hx₀
  obtain ⟨x₁, -, hx₁⟩ := term (k-1) (by omega)
  have ha : 1 ≤ a := hx₀ ▸ x₀.property.1
  have hb : a + (k-1)*d ≤ N := hx₁ ▸ x₁.property.2
  have hpos : 0 < d := by
    by_contra! hz
    have hd : d = 0 := by omega
    have heq : ({(x : ℕ) | x ∈ s} : Set ℕ) = {a} := by
      rw [hset]
      ext z
      simp only [hd, nsmul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i,hi,rfl⟩
        rfl
      · rintro rfl
        exact ⟨0, by exact_mod_cast (show 0 < k by omega), rfl⟩
    have hone : (k : ℕ∞) = 1 := by rw [← hcard, heq]; simp
    have : k = 1 := by exact_mod_cast hone
    omega
  have hd' : d ≤ (k-1)*d := by
    simpa using Nat.mul_le_mul_right d (show 1 ≤ k-1 by omega)
  refine ⟨⟨a-1,by omega⟩,⟨d,by omega⟩,hpos,by change a-1+(k-1)*d < N; omega,?_⟩
  intro i
  obtain ⟨x,hx,hval⟩ := term i.val i.isLt
  have he := hc x hx
  change q (a - 1 + i.val*d) = col
  convert he using 2; omega

private theorem guaranteeAt186 (hw : W 3 14 = 186) :
    186 ∈ mixedMonoAPGuaranteeSet 3 14 := by
  have hne : (mixedMonoAPGuaranteeSet 3 14).Nonempty := by
    by_contra he
    have hempty := Set.not_nonempty_iff_eq_empty.mp he
    rw [W, hempty, Nat.sInf_empty] at hw
    omega
  rw [← hw]
  exact Nat.sInf_mem hne

theorem h1FromParent (hw : W 3 14 = 186) : OMA.R_Green14_W_3_14_R3.H1 := by
  intro c a d
  dsimp only
  intro _ _ _
  let q (i : ℕ) : Fin 2 := if c i then 0 else 1
  rcases guaranteeAt186 hw (fun x => q (x.val - 1)) with hr | hb
  · obtain ⟨p, e, he, hbound, hmono⟩ :=
      extract_progression (by decide : 2 ≤ 3) q 0 hr
    refine ⟨true, p.val, e.val, he, hbound, ?_⟩
    intro t ht
    change t ≤ 2 at ht
    have h := hmono ⟨t, by omega⟩
    change q (p.val + t * e.val) = 0 at h
    cases hc : c (p.val + t * e.val) <;> simpa [q, hc] using h
  · obtain ⟨p, e, he, hbound, hmono⟩ :=
      extract_progression (by decide : 2 ≤ 14) q 1 hb
    refine ⟨false, p.val, e.val, he, hbound, ?_⟩
    intro t ht
    change t ≤ 13 at ht
    have h := hmono ⟨t, by omega⟩
    change q (p.val + t * e.val) = 1 at h
    cases hc : c (p.val + t * e.val) <;> simpa [q, hc] using h

end OMA.Green14H1Bridge
