import Mathlib

namespace RationalWordWitness

abbrev Entry := ZMod 7
abbrev Mat := Entry × Entry × Entry × Entry
abbrev SL7 := Matrix.SpecialLinearGroup (Fin 2) Entry

def toMatrix : Mat → Matrix (Fin 2) (Fin 2) Entry
  | (a, b, c, d) => !![a, b; c, d]

def mul : Mat → Mat → Mat
  | (a, b, c, d), (e, f, g, h) => (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)

def det : Mat → Entry
  | (a, b, c, d) => a * d - b * c

def square (a : Mat) : Mat := mul a a

def commutatorCheck (t : Mat) (p : Mat × Mat) : Prop :=
  mul (square p.1) (square p.2) = mul (square p.2) (mul (square p.1) t)

instance (t : Mat) : DecidablePred (commutatorCheck t) :=
  fun _ => inferInstanceAs (Decidable (_ = _))

def entries : List Entry := [0, 1, 2, 3, 4, 5, 6]

def members : List Mat :=
  (entries ×ˢ (entries ×ˢ (entries ×ˢ entries))).filter fun x => det x = 1

def solutions (t : Mat) : List (Mat × Mat) :=
  (members ×ˢ members).filter (commutatorCheck t)

def g : Mat := (0, 1, 6, 3)

#eval (members.length, (solutions g).length, (solutions (mul (mul g g) g)).length)

private theorem mem_entries (a : Entry) : a ∈ entries := by
  fin_cases a <;> (repeat first | apply List.mem_cons_self | apply List.mem_cons_of_mem)

private theorem members_nodup : members.Nodup := by
  have h : entries.Nodup := by decide
  exact (h.product (h.product (h.product h))).filter _

private theorem mem_members (x : Mat) : x ∈ members ↔ det x = 1 := by
  obtain ⟨a, b, c, d⟩ := x
  simp [members, mem_entries]

private theorem det_toMatrix (x : Mat) : (toMatrix x).det = det x := by
  obtain ⟨a, b, c, d⟩ := x
  exact Matrix.det_fin_two_of a b c d

private theorem mul_toMatrix (x y : Mat) : toMatrix (mul x y) = toMatrix x * toMatrix y := by
  obtain ⟨a, b, c, d⟩ := x
  obtain ⟨e, f, g, h⟩ := y
  exact (Matrix.mul_fin_two a b c d e f g h).symm

private def matrixEquiv : Mat ≃ Matrix (Fin 2) (Fin 2) Entry where
  toFun := toMatrix
  invFun A := (A 0 0, A 0 1, A 1 0, A 1 1)
  left_inv := by rintro ⟨a, b, c, d⟩; rfl
  right_inv A := (Matrix.eta_fin_two A).symm

private def slEquiv : {x : Mat // det x = 1} ≃ SL7 :=
  matrixEquiv.subtypeEquiv (fun x => by change _ ↔ (toMatrix x).det = 1; rw [det_toMatrix])

def word (x y : SL7) : SL7 :=
  let a := x * x
  let b := y * y
  a⁻¹ * b⁻¹ * a * b

private theorem commutator_eq_iff {H : Type*} [Group H] (a b t : H) :
    a⁻¹ * b⁻¹ * a * b = t ↔ a * b = b * (a * t) := by
  simp only [mul_assoc, inv_mul_eq_iff_eq_mul]

private theorem check_iff (t : Mat) (ht : det t = 1)
    (x y : {x : Mat // det x = 1}) :
    commutatorCheck t (x.val, y.val) ↔ word (slEquiv x) (slEquiv y) = slEquiv ⟨t, ht⟩ := by
  rw [word, commutator_eq_iff]
  refine Iff.trans ?_ Subtype.val_injective.eq_iff
  change mul (square x.val) (square y.val) = mul (square y.val) (mul (square x.val) t) ↔
    (toMatrix x.val * toMatrix x.val) * (toMatrix y.val * toMatrix y.val) =
      (toMatrix y.val * toMatrix y.val) * ((toMatrix x.val * toMatrix x.val) * toMatrix t)
  constructor
  · intro h
    simpa only [square, mul_toMatrix] using congrArg toMatrix h
  · intro h
    apply matrixEquiv.injective
    change toMatrix (mul (square x.val) (square y.val)) =
      toMatrix (mul (square y.val) (mul (square x.val) t))
    simpa only [square, mul_toMatrix] using h

private theorem mem_solutions (t : Mat) (p : Mat × Mat) :
    p ∈ solutions t ↔ det p.1 = 1 ∧ det p.2 = 1 ∧ commutatorCheck t p := by
  obtain ⟨x, y⟩ := p
  simp [solutions, mem_members, and_assoc]

private def subtypeAnd {α : Type*} (P Q : α → Prop) :
    {x : α // P x ∧ Q x} ≃ {x : {x : α // P x} // Q x.val} where
  toFun x := ⟨⟨x.val, x.property.1⟩, x.property.2⟩
  invFun x := ⟨x.val.val, x.val.property, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def solutionEquiv (t : Mat) (ht : det t = 1) :
    {p : Mat × Mat // p ∈ solutions t} ≃
      {p : SL7 × SL7 // word p.1 p.2 = slEquiv ⟨t, ht⟩} := by
  let P (p : Mat × Mat) := det p.1 = 1 ∧ det p.2 = 1
  let Q := commutatorCheck t
  let e₁ : {p : Mat × Mat // p ∈ solutions t} ≃ {p : Mat × Mat // P p ∧ Q p} :=
    (Equiv.refl _).subtypeEquiv (fun p => (mem_solutions t p).trans and_assoc.symm)
  let e₂ : {p : Mat × Mat // P p} ≃ SL7 × SL7 :=
    Equiv.subtypeProdEquivProd.trans (slEquiv.prodCongr slEquiv)
  refine e₁.trans ((subtypeAnd P Q).trans (e₂.subtypeEquiv ?_))
  intro p
  exact check_iff t ht ⟨p.val.1, p.property.1⟩ ⟨p.val.2, p.property.2⟩

/-- The duplicate-free list computes the number of solutions in the actual matrix group. -/
theorem length_solutions_eq_card (t : Mat) (ht : det t = 1) :
    (solutions t).length = Nat.card {p : SL7 × SL7 // word p.1 p.2 = slEquiv ⟨t, ht⟩} := by
  let e : {p : Mat × Mat // p ∈ solutions t} ≃ ↥(solutions t).toFinset :=
    (Equiv.refl _).subtypeEquiv (by simp)
  have hnodup : (solutions t).Nodup := (members_nodup.product members_nodup).filter _
  rw [← Nat.card_congr (solutionEquiv t ht), Nat.card_congr e,
    Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup hnodup]

def witness : SL7 := slEquiv ⟨g, by decide⟩

theorem length_solutions_witness :
    (solutions g).length = Nat.card {p : SL7 × SL7 // word p.1 p.2 = witness} :=
  length_solutions_eq_card g (by decide)

theorem length_solutions_witness_cube :
    (solutions (mul (mul g g) g)).length =
      Nat.card {p : SL7 × SL7 // word p.1 p.2 = witness ^ 3} := by
  have hdet : det (mul (mul g g) g) = 1 := by decide
  have heq : slEquiv ⟨mul (mul g g) g, hdet⟩ = witness ^ 3 := by
    apply Subtype.ext
    change toMatrix (mul (mul g g) g) = (toMatrix g) ^ 3
    rw [mul_toMatrix, mul_toMatrix, pow_succ, pow_two]
  rw [length_solutions_eq_card _ hdet, heq]

#print axioms length_solutions_witness
#print axioms length_solutions_witness_cube

end RationalWordWitness
