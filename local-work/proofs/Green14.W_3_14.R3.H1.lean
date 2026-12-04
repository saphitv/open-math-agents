import OMAReductions.R_Green14_W_3_14_R3

-- Step Green14.W_3_14.R3.H1: hypothesis H1 of reduction Green14.W_3_14.R3
-- Credit: @saphitv
-- H1 := ∀ (c : Nat → Bool) (a d : Nat),     let A := Finset.univ.filter (fun i : Fin 14 => c (a+i.val*d) = true)     let B := Finset.univ.filter (fun i : Fin 14 => c (185-(a+i.val*d)) = true)     (∀ n o : Nat, n = 175 ∨ n = 184 → o+n ≤ 186 →       (∃ p e : Nat, 0 < e ∧ p+2*e < n ∧ ∀ t ≤ 2,         c (o+(p+t*e)) = true ∨ c (o+(n-1-(p+t*e))) = true) ∧       (∃ p e : Nat, 0 < e ∧ p+13*e < n ∧ ∀ t ≤ 13,         c (o+(p+t*e)) = false ∨ c (o+(n-1-(p+t*e))) = false)) →     (0 < a ∧ 0 < d ∧ a+13*d < 185 ∧ A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧       (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x.val+z.val=2*y.val → x=z) ∧       (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x.val+z.val=2*y.val → x=z) ∧       A.card+B.card ≤ 12) →     (A.card ≤ 5 ∨ B.card ≤ 5) →     ∃ (b : Bool) (p e : Nat), 0 < e ∧ p+(if b then 2 else 13)*e < 186 ∧       ∀ t ≤ (if b then 2 else 13 : Nat), c (p+t*e) = b

theorem OMA.solution : OMA.R_Green14_W_3_14_R3.H1 := by
  sorry

