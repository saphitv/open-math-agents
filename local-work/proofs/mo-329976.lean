import OMAStatements.S_mo_329976

namespace OMA.S_mo_329976

open scoped commutatorElement
private def IsTorsion (x : Qbar) : Prop := ∃ n : ℕ, 0 < n ∧ x ^ n = 1

private theorem torsion_map (σ : G) {x : Qbar} (h : IsTorsion x) : IsTorsion (σ x) := by
  obtain ⟨n, hn, hx⟩ := h
  exact ⟨n, hn, by rw [← map_pow, hx, map_one]⟩

private theorem radical_map (σ : G) {x : Qbar} (h : IsRadical x) : IsRadical (σ x) := by
  obtain ⟨n, q, hn, hx⟩ := h
  exact ⟨n, q, hn, by rw [← map_pow, hx, σ.commutes]⟩

private theorem commute_on_torsion (σ τ : G) {x : Qbar} (hx : IsTorsion x) :
    σ (τ x) = τ (σ x) := by
  obtain ⟨n, hn, hx⟩ := hx
  have : NeZero n := ⟨hn.ne'⟩
  have : IsAlgClosure ℚ Qbar := algebraicClosure.isAlgClosure ℚ ℂ
  have : IsAlgClosed Qbar := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.prim (M := Qbar) (n := n)
  obtain ⟨k, _, rfl⟩ := hz.eq_pow_of_pow_eq_one hx
  obtain ⟨a, _, ha⟩ := hz.eq_pow_of_pow_eq_one (ξ := σ z) (by rw [← map_pow, hz.pow_eq_one, map_one])
  obtain ⟨b, _, hb⟩ := hz.eq_pow_of_pow_eq_one (ξ := τ z) (by rw [← map_pow, hz.pow_eq_one, map_one])
  simp only [map_pow]
  rw [← hb, ← ha, map_pow, map_pow, ← ha, ← hb]
  simp [← pow_mul, Nat.mul_comm a b]

private theorem commutator_fixes {s : Set Qbar}
    (stable : ∀ (σ : G) {x : Qbar}, x ∈ s → σ x ∈ s) (σ τ : G)
    (h : ∀ x ∈ s, σ (τ x) = τ (σ x)) : ⁅σ, τ⁆ ∈ fixingSubgroup G s := by
  rw [mem_fixingSubgroup_iff]
  intro x hx
  let y := σ.symm (τ.symm x)
  have hy := stable σ.symm (stable τ.symm hx)
  have he := h y hy
  change σ (τ (σ.symm (τ.symm x))) = x
  simpa [y] using he

/-- Commutators act trivially on roots of unity. -/
private theorem commutator_fixes_torsion :
    derivedSeries G 1 ≤ fixingSubgroup G {x | IsTorsion x} := by
  apply Subgroup.commutator_le.mpr
  intro σ _ τ _
  exact commutator_fixes (s := {x | IsTorsion x}) (fun s _ hx => torsion_map s hx) σ τ (fun _ hx => commute_on_torsion σ τ hx)

private theorem radical_ratio {x : Qbar} (hx : IsRadical x) (h₀ : x ≠ 0) (σ : G) :
    IsTorsion (σ x / x) := by
  obtain ⟨n, q, hn, hx⟩ := hx
  exact ⟨n, hn, by rw [div_pow, ← map_pow, hx, σ.commutes]; rw [← hx]; exact div_self (pow_ne_zero _ h₀)⟩

/-- The second derived subgroup fixes every rational radical. -/
private theorem derived_two_fixes :
    derivedSeries G 2 ≤ fixingSubgroup G {x | IsRadical x} := by
  apply Subgroup.commutator_le.mpr
  intro σ hσ τ hτ
  apply commutator_fixes (s := {x | IsRadical x}) (fun s _ hx => radical_map s hx) σ τ
  intro x hx
  change IsRadical x at hx
  by_cases h₀ : x = 0
  · simp [h₀]
  have hs : σ (τ x / x) = τ x / x :=
    (mem_fixingSubgroup_iff G).mp (commutator_fixes_torsion hσ) _ (radical_ratio hx h₀ τ)
  have ht : τ (σ x / x) = σ x / x :=
    (mem_fixingSubgroup_iff G).mp (commutator_fixes_torsion hτ) _ (radical_ratio hx h₀ σ)
  rw [map_div₀] at hs ht
  have hs₀ := (map_ne_zero σ).mpr h₀
  have ht₀ := (map_ne_zero τ).mpr h₀
  field_simp [h₀, hs₀, ht₀] at hs ht
  apply mul_right_cancel₀ h₀
  linear_combination hs - ht

private abbrev S5 := Equiv.Perm (Fin 5)

/-- Each parity class in the symmetric group on five letters contains distinct conjugacy classes. -/
private theorem two_classes (π : S5) : ∃ v w : S5,
    v.sign = π.sign ∧ w.sign = π.sign ∧ ¬ IsConj v w := by
  let a : S5 := Equiv.swap 0 1
  let b : S5 := Equiv.swap 1 2
  let c : S5 := Equiv.swap 2 3
  have ha : a.sign = -1 := Equiv.Perm.sign_swap (by decide)
  have hb : b.sign = -1 := Equiv.Perm.sign_swap (by decide)
  have hc : c.sign = -1 := Equiv.Perm.sign_swap (by decide)
  rcases Int.units_eq_one_or π.sign with h | h
  · refine ⟨1, a*c, by simp [h], by simp [map_mul, ha, hc, h], ?_⟩
    rw [isConj_one_right]
    decide
  · refine ⟨a, a*b*c, ha.trans h.symm, by simp [map_mul, ha, hb, hc, h], ?_⟩
    intro he
    have hk := IsConj.pow 2 he
    have h₁ : a^2 = 1 := by decide
    have h₂ : (a*b*c)^2 ≠ 1 := by decide
    rw [h₁, isConj_one_right] at hk
    exact h₂ hk

/-- The image of the second derived subgroup contains every even permutation. -/
private theorem not_determined_of_s5 (φ : G →* S5) (hφ : Function.Surjective φ)
    (σ : G) : ¬ Determined σ := by
  intro hσ
  have h5 : 5 ≤ Nat.card (Fin 5) := by simp
  have ht : (derivedSeries G 2).map φ = alternatingGroup (Fin 5) := by
    rw [map_derivedSeries_eq hφ, derivedSeries_succ, derivedSeries_one,
      alternatingGroup.commutator_perm_eq h5, commutator_alternatingGroup_eq_self h5]
  have all_conj (v : S5) (hv : v.sign = (φ σ).sign) : IsConj v (φ σ) := by
    have hm : (φ σ)⁻¹ * v ∈ (derivedSeries G 2).map φ := by
      rw [ht, Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hv, inv_mul_cancel]
    obtain ⟨δ, hδ, he⟩ := Subgroup.mem_map.mp hm
    have agree (x : Qbar) (hx : IsRadical x) : (σ * δ) x = σ x :=
      congrArg σ ((mem_fixingSubgroup_iff G).mp (derived_two_fixes hδ) x hx)
    simpa [map_mul, he] using φ.map_isConj (hσ (σ * δ) agree)
  obtain ⟨v, w, hv, hw, hne⟩ := two_classes (φ σ)
  exact hne ((all_conj v hv).trans (all_conj w hw).symm)

/- The quintic calculation below is adapted from Thomas Browning's mathlib file
Archive/Wiedijk100Theorems/AbelRuffini.lean. Copyright (c) 2021 Thomas Browning.
Released under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0). -/
namespace Quintic

open Function Polynomial Polynomial.Gal Ideal

local instance {p : ℚ[X]} : Fact ((p.map (algebraMap ℚ ℂ)).Splits) := splits_ℚ_ℂ

variable (R : Type*) [CommRing R] (a b : ℕ)

/-- A quintic polynomial that we will show is irreducible -/
noncomputable def Φ : R[X] :=
  X ^ 5 - C (a : R) * X + C (b : R)

variable {R}

@[simp]
theorem map_Phi {S : Type*} [CommRing S] (f : R →+* S) : (Φ R a b).map f = Φ S a b := by simp [Φ]

@[simp]
theorem coeff_zero_Phi : (Φ R a b).coeff 0 = (b : R) := by simp [Φ, coeff_X_pow]

@[simp]
theorem coeff_five_Phi : (Φ R a b).coeff 5 = 1 := by
  simp [Φ, -map_natCast]

variable [Nontrivial R]

theorem degree_Phi : (Φ R a b).degree = ((5 : ℕ) : WithBot ℕ) := by
  suffices degree (X ^ 5 - C (a : R) * X) = ((5 : ℕ) : WithBot ℕ) by
    rwa [Φ, degree_add_eq_left_of_degree_lt]
    convert! (degree_C_le (R := R)).trans_lt (WithBot.coe_lt_coe.mpr (show 0 < 5 by simp))
  rw [degree_sub_eq_left_of_degree_lt] <;> rw [degree_X_pow]
  exact (degree_C_mul_X_le (a : R)).trans_lt (WithBot.coe_lt_coe.mpr (show 1 < 5 by simp))

theorem natDegree_Phi : (Φ R a b).natDegree = 5 :=
  natDegree_eq_of_degree_eq_some (degree_Phi a b)

theorem leadingCoeff_Phi : (Φ R a b).leadingCoeff = 1 := by
  rw [Polynomial.leadingCoeff, natDegree_Phi, coeff_five_Phi]

theorem monic_Phi : (Φ R a b).Monic :=
  leadingCoeff_Phi a b

theorem irreducible_Phi (p : ℕ) (hp : p.Prime) (hpa : p ∣ a) (hpb : p ∣ b) (hp2b : ¬p ^ 2 ∣ b) :
    Irreducible (Φ ℚ a b) := by
  rw [← map_Phi a b (Int.castRingHom ℚ), ← IsPrimitive.Int.irreducible_iff_irreducible_map_cast]
  on_goal 1 =>
    apply irreducible_of_eisenstein_criterion
    · rwa [span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero), Int.prime_iff_natAbs_prime]
    · rw [leadingCoeff_Phi, mem_span_singleton]
      exact mod_cast mt Nat.dvd_one.mp hp.ne_one
    · intro n hn
      rw [mem_span_singleton]
      rw [degree_Phi] at hn; norm_cast at hn
      interval_cases n <;>
      simp +decide only [Φ, coeff_X_pow, coeff_C, Int.natCast_dvd_natCast.mpr,
        hpb, if_true, coeff_C_mul, if_false, coeff_X_zero, hpa, coeff_add, zero_add, mul_zero,
        coeff_sub, add_zero, zero_sub, dvd_neg, neg_zero, dvd_mul_of_dvd_left]
    · simp only [degree_Phi, ← WithBot.coe_zero]
      decide
    · rw [coeff_zero_Phi, span_singleton_pow, mem_span_singleton]
      exact mt Int.natCast_dvd_natCast.mp hp2b
  all_goals exact Monic.isPrimitive (monic_Phi a b)

theorem real_roots_Phi_le : Fintype.card ((Φ ℚ a b).rootSet ℝ) ≤ 3 := by
  rw [← map_Phi a b (algebraMap ℤ ℚ), Φ, ← one_mul (X ^ 5), ← C_1]
  apply (card_rootSet_le_derivative _).trans
    (Nat.succ_le_succ ((card_rootSet_le_derivative _).trans (Nat.succ_le_succ _)))
  suffices (Polynomial.rootSet (C (20 : ℚ) * X ^ 3) ℝ).Subsingleton by
    norm_num [map_ofNat, Fintype.card_le_one_iff_subsingleton, ← mul_assoc] at *
    exact this
  rw [rootSet_C_mul_X_pow] <;>
  norm_num

theorem real_roots_Phi_ge_aux (hab : b < a) :
    ∃ x y : ℝ, x ≠ y ∧ aeval x (Φ ℚ a b) = 0 ∧ aeval y (Φ ℚ a b) = 0 := by
  let f : ℝ → ℝ := fun x : ℝ => aeval x (Φ ℚ a b)
  have hf : f = fun x : ℝ => x ^ 5 - a * x + b := by simp [f, Φ]
  have hc : ∀ s : Set ℝ, ContinuousOn f s := fun s => (Φ ℚ a b).continuousOn_aeval
  have ha : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr (Nat.one_le_of_lt hab)
  have hle : (0 : ℝ) ≤ 1 := zero_le_one
  have hf0 : 0 ≤ f 0 := by simp [hf]
  by_cases hb : (1 : ℝ) - a + b < 0
  · have hf1 : f 1 < 0 := by simp [hf, hb]
    have hfa : 0 ≤ f a := by
      simp_rw [hf, ← sq]
      refine add_nonneg (sub_nonneg.mpr (pow_right_mono₀ ha ?_)) ?_ <;> norm_num
    obtain ⟨x, ⟨-, hx1⟩, hx2⟩ := intermediate_value_Ico' hle (hc _) (Set.mem_Ioc.mpr ⟨hf1, hf0⟩)
    obtain ⟨y, ⟨hy1, -⟩, hy2⟩ := intermediate_value_Ioc ha (hc _) (Set.mem_Ioc.mpr ⟨hf1, hfa⟩)
    exact ⟨x, y, (hx1.trans hy1).ne, hx2, hy2⟩
  · replace hb : (b : ℝ) = a - 1 := by linarith [show (b : ℝ) + 1 ≤ a from mod_cast hab]
    have hf1 : f 1 = 0 := by simp [hf, hb]
    have hfa :=
      calc
        f (-a) = (a : ℝ) ^ 2 - (a : ℝ) ^ 5 + b := by
          norm_num [hf, ← sq, sub_eq_add_neg, add_comm, Odd.neg_pow (by decide : Odd 5)]
        _ ≤ (a : ℝ) ^ 2 - (a : ℝ) ^ 3 + (a - 1) := by gcongr <;> linarith
        _ = -((a : ℝ) - 1) ^ 2 * (a + 1) := by ring
        _ ≤ 0 := by nlinarith
    have ha' := neg_nonpos.mpr (hle.trans ha)
    obtain ⟨x, ⟨-, hx1⟩, hx2⟩ := intermediate_value_Icc ha' (hc _) (Set.mem_Icc.mpr ⟨hfa, hf0⟩)
    exact ⟨x, 1, (hx1.trans_lt zero_lt_one).ne, hx2, hf1⟩

theorem real_roots_Phi_ge (hab : b < a) : 2 ≤ Fintype.card ((Φ ℚ a b).rootSet ℝ) := by
  have q_ne_zero : Φ ℚ a b ≠ 0 := (monic_Phi a b).ne_zero
  obtain ⟨x, y, hxy, hx, hy⟩ := real_roots_Phi_ge_aux a b hab
  have key : ↑({x, y} : Finset ℝ) ⊆ (Φ ℚ a b).rootSet ℝ := by
    simp [Set.insert_subset, mem_rootSet_of_ne q_ne_zero, hx, hy]
  convert! Fintype.card_le_of_embedding (Set.embeddingOfSubset _ _ key)
  simp only [Finset.coe_sort_coe, Fintype.card_coe, Finset.card_singleton,
    Finset.card_insert_of_notMem (mt Finset.mem_singleton.mp hxy)]

theorem complex_roots_Phi (h : (Φ ℚ a b).Separable) : Fintype.card ((Φ ℚ a b).rootSet ℂ) = 5 :=
  (card_rootSet_eq_natDegree h (IsAlgClosed.splits _)).trans (natDegree_Phi a b)

theorem gal_Phi (hab : b < a) (h_irred : Irreducible (Φ ℚ a b)) :
    Bijective (galActionHom (Φ ℚ a b) ℂ) := by
  apply galActionHom_bijective_of_prime_degree' h_irred
  · simp only [natDegree_Phi]; decide
  · rw [complex_roots_Phi a b h_irred.separable, Nat.succ_le_succ_iff]
    exact (real_roots_Phi_le a b).trans (Nat.le_succ 3)
  · simp_rw [complex_roots_Phi a b h_irred.separable, Nat.succ_le_succ_iff]
    exact real_roots_Phi_ge a b hab

end Quintic

private theorem none_determined (σ : G) : ¬ Determined σ := by
  classical
  let p := Quintic.Φ ℚ 4 2
  have hirr : Irreducible p := Quintic.irreducible_Phi 4 2 2 (by decide) (by decide) (by decide) (by decide)
  have : IsAlgClosure ℚ Qbar := algebraicClosure.isAlgClosure ℚ ℂ
  have : IsAlgClosed Qbar := IsAlgClosure.isAlgClosed ℚ
  let j : p.SplittingField →ₐ[ℚ] Qbar := IsAlgClosed.lift
  let : Algebra p.SplittingField Qbar := j.toRingHom.toAlgebra
  have : IsScalarTower ℚ p.SplittingField Qbar :=
    IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  let restrict : G →* p.Gal := AlgEquiv.restrictNormalHom p.SplittingField
  have hres : Function.Surjective restrict := AlgEquiv.restrictNormalHom_surjective Qbar
  have : Fact ((p.map (algebraMap ℚ ℂ)).Splits) := Polynomial.Gal.splits_ℚ_ℂ
  let e := Fintype.equivFinOfCardEq (Quintic.complex_roots_Phi 4 2 hirr.separable)
  exact not_determined_of_s5
    (e.permCongrHom.toMonoidHom.comp ((Polynomial.Gal.galActionHom p ℂ).comp restrict))
    (e.permCongrHom.surjective.comp ((Quintic.gal_Phi 4 2 (by decide) hirr).2.comp hres)) σ

end OMA.S_mo_329976

theorem OMA.solution : type_of% @OMA.S_mo_329976.main := by
  intro σ hσ
  exact (OMA.S_mo_329976.none_determined σ hσ).elim
