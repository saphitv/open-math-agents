import OMAStatements.S_mo_268929

namespace CompositeGameGaps

open OMA.S_mo_268929

theorem next_le_of_color {m t : ℕ} (hlt : m < t) (color : omega t = omega m) :
    OMA.S_mo_268929.next m ≤ t :=
  Nat.sInf_le (show t ∈ {j : ℕ | m < j ∧ omega j = omega m} from ⟨hlt, color⟩)

theorem color_le_log {m N : ℕ} (hpos : 0 < m) (hm : m ≤ N) : omega m ≤ Nat.log 2 N := by
  apply Nat.le_log_of_pow_le (by decide)
  calc
    2 ^ omega m ≤ ∏ p ∈ m.primeFactors, p :=
      Finset.pow_card_le_prod _ id 2 fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ m := Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd m)
    _ ≤ N := hm

noncomputable def largeGaps (L R D : ℕ) : Finset ℕ :=
  (Finset.Icc L R).filter fun m => m + D ≤ OMA.S_mo_268929.next m

private theorem bucket_lt {m t D : ℕ} (hD : 0 < D) (h : m + D ≤ t) : m / D < t / D := by
  have hdiv := Nat.div_le_div_right (c := D) h
  rwa [Nat.add_div_right _ hD] at hdiv

theorem count_large (L R D : ℕ) (hL : 0 < L) (hD : 0 < D) :
    (largeGaps L R D).card ≤ (Nat.log 2 R + 1) * (R/D + 1 - L/D) := by
  let F := fun m : ℕ => (omega m, m/D)
  let box := (Finset.range (Nat.log 2 R + 1)) ×ˢ (Finset.Icc (L/D) (R/D))
  have inside : ∀ m ∈ largeGaps L R D, F m ∈ box := by
    intro m hm
    obtain ⟨⟨hl,hr⟩,_⟩ := (show (L ≤ m ∧ m ≤ R) ∧ _ from by simpa [largeGaps] using hm)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (color_le_log (hL.trans_le hl) hr)), Finset.mem_Icc.mpr
      ⟨Nat.div_le_div_right hl, Nat.div_le_div_right hr⟩⟩
  have separate {m t : ℕ} (hm : m ∈ largeGaps L R D) (hlt : m < t) (eqn : F m = F t) : False := by
    have color : omega t = omega m := (congrArg Prod.fst eqn).symm
    have le := (Finset.mem_filter.mp hm).2.trans (next_le_of_color hlt color)
    exact (bucket_lt hD le).ne (congrArg Prod.snd eqn)
  have bound := Finset.card_le_card_of_injOn F inside (by
    intro m hm t ht eqn
    exact le_antisymm (le_of_not_gt fun h => separate ht h eqn.symm)
      (le_of_not_gt fun h => separate hm h eqn))
  simpa [box, Nat.card_Icc] using bound


private theorem even_seed (m : ℕ) (hm : 1 < m) :
    ∃ u ≤ m, 2 ∈ u.primeFactors ∧ omega u = omega m := by
  by_cases h : 2 ∈ m.primeFactors
  · exact ⟨m,le_rfl,h,rfl⟩
  let p := m.minFac
  have hp : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩
  let T := m.primeFactors.erase p
  let S := insert 2 T
  have h2 : 2 ∉ T := fun ht => h (Finset.mem_of_mem_erase ht)
  have primes : ∀ q ∈ S, Nat.Prime q := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · decide
    · exact Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
  let u := ∏ q ∈ S, q
  have hu : u.primeFactors = S := Nat.primeFactors_prod primes
  refine ⟨u,?_,hu ▸ Finset.mem_insert_self 2 T,?_⟩
  · calc
      u = 2 * ∏ q ∈ T,q := Finset.prod_insert h2
      _ ≤ p * ∏ q ∈ T,q := Nat.mul_le_mul_right _ (Nat.minFac_prime (by omega : m ≠ 1)).two_le
      _ = ∏ q ∈ m.primeFactors,q := by
        rw [mul_comm]; exact Finset.prod_erase_mul _ id hp
      _ ≤ m := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd _)
  · simp only [omega,hu,S,Finset.card_insert_of_notMem h2,T,Finset.card_erase_add_one hp]

private theorem double {u : ℕ} (h2 : 2 ∈ u.primeFactors) :
    (2*u).primeFactors = u.primeFactors := by
  have hn := (Nat.mem_primeFactors.mp h2).2.2
  rw [Nat.primeFactors_mul (by decide) hn, Nat.prime_two.primeFactors]
  simpa using Finset.insert_eq_of_mem h2

theorem successor_bound (m X : ℕ) (hm : 1 < m) (hx : m ≤ X) :
    ∃ y, X < y ∧ y ≤ 2*X ∧ omega y = omega m := by
  obtain ⟨u,hum,h2,col⟩ := even_seed m hm
  have near (x : ℕ) (hux : u ≤ x) :
      ∃ v, x < v ∧ v ≤ 2*x ∧ 2 ∈ v.primeFactors ∧ omega v = omega u := by
    induction x,hux using Nat.le_induction with
    | base =>
      have pos := (Nat.mem_primeFactors.mp h2).2.2
      exact ⟨2*u,by omega,le_rfl,double h2 ▸ h2,congrArg Finset.card (double h2)⟩
    | succ x _ ih =>
      obtain ⟨v,lo,hi,hv,hc⟩ := ih
      by_cases h : x+1 < v
      · exact ⟨v,h,by omega,hv,hc⟩
      · have eq : v = x+1 := by omega
        exact ⟨2*v,by omega,by omega,double hv ▸ hv,(congrArg Finset.card (double hv)).trans hc⟩
  obtain ⟨y,lo,hi,_,hy⟩ := near X (hum.trans hx)
  exact ⟨y,lo,hi,hy.trans col⟩

theorem next_bound {m : ℕ} (hm : 1 < m) : OMA.S_mo_268929.next m ≤ 2*m := by
  obtain ⟨y,lo,hi,h⟩ := successor_bound m m hm le_rfl
  exact (next_le_of_color lo h).trans hi


theorem sum_excess (N : ℕ) :
    ∑ m ∈ Finset.Icc 2 N, (step m - 2*m) ≤ (Nat.log 2 N + 1) * (2*N) := by
  let I := Finset.Icc 2 N
  let J := fun m => Finset.Ico m (OMA.S_mo_268929.next m)
  let box := (Finset.range (Nat.log 2 N+1)) ×ˢ (Finset.range (2*N))
  let F := fun z : (Σ _ : ℕ, ℕ) => (omega z.1,z.2)
  have inside : ∀ z ∈ I.sigma J, F z ∈ box := by
    rintro ⟨m,t⟩ hz
    obtain ⟨hm,ht⟩ := Finset.mem_sigma.mp hz
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hm
    obtain ⟨_,ht'⟩ := Finset.mem_Ico.mp ht
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (color_le_log (by omega) hi)),
      Finset.mem_range.mpr (ht'.trans_le ((next_bound lo).trans (by omega)))⟩
  have separate {m t a : ℕ} (hm : a ∈ J m) (ht : a ∈ J t) (h : m < t)
      (hc : omega m = omega t) : False := by
    exact ((Finset.mem_Ico.mp hm).2.trans_le (next_le_of_color h hc.symm)).not_ge
      (Finset.mem_Ico.mp ht).1
  have count := Finset.card_le_card_of_injOn F inside (by
    rintro ⟨m,a⟩ hm ⟨t,b⟩ ht eqn
    have hc : omega m = omega t := congrArg Prod.fst eqn
    have e : a = b := congrArg Prod.snd eqn
    subst b
    have H := (Finset.mem_sigma.mp hm).2
    have K := (Finset.mem_sigma.mp ht).2
    have mt : m = t := le_antisymm (le_of_not_gt fun h => separate K H h hc.symm)
      (le_of_not_gt fun h => separate H K h hc)
    subst t
    rfl)
  have diff (m : ℕ) : step m - 2*m = OMA.S_mo_268929.next m - m := by unfold step; omega
  simpa [diff, I, J, box, Nat.card_Ico] using count

#print axioms sum_excess
#print axioms next_bound
#print axioms count_large
end CompositeGameGaps
