import Mathlib

/-! Finite conductor for smooth characters of the units in the p-adic integers. -/

open Topology
namespace PadicConductors
variable (p : ℕ) [hp : Fact p.Prime]

noncomputable def red (n : ℕ) : ℤ_[p]ˣ →* (ZMod (p^n))ˣ :=
  Units.map (PadicInt.toZModPow n).toMonoidHom

theorem surj (n : ℕ) : Function.Surjective (red p n) := by
  cases n with
  | zero =>
    intro u
    refine ⟨1,?_⟩
    simpa only [pow_zero] using (show ((red p 0) 1) = u by
      have : Subsingleton (ZMod (p^0)) := by simp only [pow_zero]; infer_instance
      exact Subsingleton.elim _ _)
  | succ n =>
    intro u
    let a := (u : ZMod (p^(n+1))).val
    have ha : (a : ZMod (p^(n+1))) = u := ZMod.natCast_zmod_val _
    have cop : a.Coprime (p^(n+1)) := (ZMod.isUnit_iff_coprime ..).mp (ha ▸ u.isUnit)
    have nd := hp.out.coprime_iff_not_dvd.mp ((Nat.coprime_pow_right_iff (by omega) _ _).mp cop).symm
    have unit : IsUnit (a : ℤ_[p]) := by
      by_contra bad
      have dv := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp bad)
      apply nd
      have d : (p : ℤ)^1 ∣ (a : ℤ) :=
        (PadicInt.pow_p_dvd_int_iff (p:=p) 1 a).mp (by simpa using dv)
      exact_mod_cast (show (p : ℤ) ∣ (a : ℤ) by simpa using d)
    refine ⟨unit.unit,Units.ext ?_⟩
    change PadicInt.toZModPow (n+1) (unit.unit : ℤ_[p]) = _
    rw [unit.unit_spec,map_natCast,ha]

theorem mem_ker_iff (n : ℕ) (u : ℤ_[p]ˣ) : u ∈ (red p n).ker ↔
    ‖(u : ℤ_[p])-1‖ ≤ (p : ℝ)^(-(n : ℤ)) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow,← PadicInt.ker_toZModPow,RingHom.mem_ker,
    map_sub,map_one,sub_eq_zero,MonoidHom.mem_ker]
  exact Units.ext_iff

theorem open_ker (n : ℕ) : IsOpen ((red p n).ker : Set ℤ_[p]ˣ) := by
  let r := (p : ℝ)^(-(n : ℤ))
  have hp₀ : (0 : ℝ)<p := by exact_mod_cast hp.out.pos
  have hpos : 0<r := zpow_pos hp₀ _
  apply (red p n).ker.isOpen_of_mem_nhds (g:=1)
  have ball := Units.continuous_val.continuousAt (x:= (1 : ℤ_[p]ˣ))
    (Metric.ball_mem_nhds (1 : ℤ_[p]) hpos)
  change Units.val ⁻¹' Metric.ball (1 : ℤ_[p]) r ∈ 𝓝 (1 : ℤ_[p]ˣ) at ball
  apply Filter.mem_of_superset ball
  intro u hu
  exact (mem_ker_iff p n u).mpr ((show ‖(u : ℤ_[p])-1‖ < r by
    simpa only [Set.mem_preimage,Metric.mem_ball,dist_eq_norm] using hu).le)

theorem open_iff_contains (H : Subgroup ℤ_[p]ˣ) :
    IsOpen (H : Set ℤ_[p]ˣ) ↔ ∃ n, (red p n).ker ≤ H := by
  constructor
  · intro h
    obtain ⟨ε,εpos,ball⟩ := Metric.isOpen_iff.mp (Units.isOpenMap_val _ h)
      (1 : ℤ_[p]) ⟨1,H.one_mem,rfl⟩
    have p₁ : (1 : ℝ)<p := by exact_mod_cast hp.out.one_lt
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one εpos (inv_lt_one_of_one_lt₀ p₁)
    refine ⟨n,fun u hu => ?_⟩
    have close := (mem_ker_iff p n u).mp hu
    rw [zpow_neg,zpow_natCast,← inv_pow] at close
    obtain ⟨v,hv,e⟩ := ball ((Metric.mem_ball.trans (by rw [dist_eq_norm])).mpr (close.trans_lt hn))
    exact Units.val_injective e ▸ hv
  · rintro ⟨n,sub⟩
    exact Subgroup.isOpen_mono sub (open_ker p n)

/-- On the units, a smooth character factors uniquely at any level whose principal
congruence subgroup it kills. -/
theorem factor_at {G : Type*} [Group G] (χ : ℤ_[p]ˣ →* G) (n : ℕ) :
    (red p n).ker ≤ χ.ker ↔ ∃! ψ : (ZMod (p^n))ˣ →* G, ψ.comp (red p n) = χ := by
  constructor
  · intro sub
    let ψ := MonoidHom.liftOfSurjective _ (surj p n) ⟨χ,sub⟩
    have eqn : ψ.comp (red p n) = χ := MonoidHom.liftOfRightInverse_comp ..
    exact ⟨ψ,eqn,fun g hg => (MonoidHom.cancel_right (surj p n)).mp (hg.trans eqn.symm)⟩
  · rintro ⟨ψ,e,_⟩ u hu
    rw [← e,MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp hu,map_one]

theorem smooth_iff {G : Type*} [Group G] (χ : ℤ_[p]ˣ →* G) :
    IsOpen (χ.ker : Set ℤ_[p]ˣ) ↔ ∃ n, ∃! ψ : (ZMod (p^n))ˣ →* G, ψ.comp (red p n) = χ := by
  simpa only [← factor_at] using open_iff_contains p χ.ker

#print axioms smooth_iff
noncomputable def pull (n : ℕ) (D : DirichletCharacter ℂ (p^n)) : ℤ_[p]ˣ →* ℂˣ :=
  D.toUnitHom.comp (red p n)

theorem pull_injective (n : ℕ) : Function.Injective (pull p n) := by
  intro D F h
  exact MulChar.equivToUnitHom.injective ((MonoidHom.cancel_right (surj p n)).mp h)

theorem pull_change {m n : ℕ} (h : m ≤ n) (D : DirichletCharacter ℂ (p^m)) :
    pull p n (DirichletCharacter.changeLevel (pow_dvd_pow p h) D) = pull p m D := by
  unfold pull
  rw [DirichletCharacter.changeLevel_toUnitHom,MonoidHom.comp_assoc]
  congr 1
  ext u : 1
  apply Units.ext
  exact PadicInt.cast_toZModPow m n h (u : ℤ_[p])

theorem primitive_min {m n : ℕ} {D : DirichletCharacter ℂ (p^n)}
    (prim : D.IsPrimitive) {F : DirichletCharacter ℂ (p^m)}
    (h : pull p n D = pull p m F) : n ≤ m := by
  by_contra! lt
  have eqn := pull_injective p n (h.trans (pull_change p lt.le F).symm)
  have fac : D.FactorsThrough (p^m) := ⟨_,F,eqn⟩
  have hle : D.conductor ≤ p^m := Nat.sInf_le (s := D.conductorSet) fac
  rw [prim] at hle
  exact (Nat.pow_lt_pow_right hp.out.one_lt lt).not_ge hle

abbrev Parameter := Σ n : ℕ, {D : DirichletCharacter ℂ (p^n) // D.IsPrimitive}

/-- Every smooth unit character is obtained from exactly one primitive Dirichlet
character at exactly one power of p, including conductor 1 for the trivial character. -/
theorem primitive_classification (χ : ℤ_[p]ˣ →* ℂˣ) :
    IsOpen (χ.ker : Set ℤ_[p]ˣ) ↔ ∃! w : Parameter p, pull p w.1 w.2.val = χ := by
  classical
  constructor
  · intro h
    have someLevel : ∃ n, ∃ D : DirichletCharacter ℂ (p^n), pull p n D = χ := by
      obtain ⟨n,g,eqn,_⟩ := (smooth_iff p χ).mp h
      exact ⟨n,MulChar.ofUnitHom g,by simpa [pull] using eqn⟩
    let n := Nat.find someLevel
    obtain ⟨D,hD⟩ := Nat.find_spec someLevel
    have prim : D.IsPrimitive := by
      obtain ⟨k,hk,eqn⟩ := (Nat.dvd_prime_pow hp.out).mp D.conductor_dvd_level
      have fac := D.factorsThrough_conductor
      rw [eqn] at fac
      obtain ⟨_,F,hF⟩ := fac
      have hh : pull p k F = χ := (pull_change p hk F).symm.trans (hF ▸ hD)
      have le : n ≤ k := Nat.find_min' someLevel ⟨F,hh⟩
      exact eqn.trans (congrArg (p^·) (le_antisymm hk le))
    refine ⟨⟨n,D,prim⟩,hD,?_⟩
    rintro ⟨m,F,hF⟩ e
    change pull p m F = χ at e
    have eqn : m = n := le_antisymm (primitive_min p hF (e.trans hD.symm))
      (primitive_min p prim (hD.trans e.symm))
    subst m
    have d : F = D := pull_injective p n (e.trans hD.symm)
    subst F
    rfl
  · rintro ⟨⟨n,D,_⟩,h,_⟩
    apply (open_iff_contains p χ.ker).mpr
    refine ⟨n,fun u hu => ?_⟩
    change pull p n D = χ at h
    rw [← h,MonoidHom.mem_ker,pull,MonoidHom.comp_apply,MonoidHom.mem_ker.mp hu,map_one]

#print axioms primitive_classification
end PadicConductors
