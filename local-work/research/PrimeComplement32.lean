import OMAReductions.R_Erdos32_erdos_32_R1

/-! Parity transfer and exact block covers for Erdős 32. -/

open Finset Filter Asymptotics OMA.R_Erdos32_erdos_32_R1
open scoped Classical

namespace PrimeComplement32

abbrev T (j : ℕ) := 2 ^ (2 ^ j)
abbrev W (j : ℕ) := ((2 ^ j : ℕ) : ℝ) ^ 2
abbrev covered (B : Finset ℕ) (n : ℕ) := ∃ p, p.Prime ∧ ∃ a ∈ B, n = p + a
noncomputable def missed (P : ℕ → Prop) (L U : ℕ) (B : Finset ℕ) :=
  (Ico L U).filter fun n => P n ∧ ¬ covered B n

def Blocks (P : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∃ B : Finset ℕ,
    (∀ a ∈ B, T j ≤ a) ∧ (B.card : ℝ) ≤ ε * W j ∧
    ((missed P (T (j+1)) (T (j+2)) B).card : ℝ) ≤ ε * W j

lemma room {e : ℝ} (he : 0 < e) : ∀ᶠ j : ℕ in atTop, 1 ≤ e * W j := by
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / e)
  filter_upwards [eventually_ge_atTop k] with j hj
  have h : (k : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast hj.trans j.lt_two_pow_self.le
  have h1 : (1 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hsq : ((2 ^ j : ℕ) : ℝ) ≤ W j := by dsimp [W]; nlinarith
  simpa [mul_comm] using (div_le_iff₀ he).mp (hk.trans (h.trans hsq))

lemma transfer {P Q : ℕ → Prop} (step : ∀ n, Q (n + 1) → P n) :
    Blocks P → Blocks Q := by
  intro h e he
  have he' : 0 < e / 2 := half_pos he
  filter_upwards [h (e / 2) he', room he'] with j hj hroom
  obtain ⟨B, hB, hsize, hex⟩ := hj
  let L := T (j+1)
  let U := T (j+2)
  let C := B.image Nat.succ
  have hsub : missed Q L U C ⊆ insert L ((missed P L U B).image Nat.succ) := by
    intro n hn
    obtain ⟨hI, hQ, hbad⟩ := mem_filter.mp hn
    obtain ⟨hL, hU⟩ := mem_Ico.mp hI
    by_cases hboundary : n = L
    · exact mem_insert.mpr (Or.inl hboundary)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      apply mem_insert_of_mem
      apply mem_image.mpr
      refine ⟨m, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, step m hQ, ?_⟩, rfl⟩
      rintro ⟨p, hp, a, ha, hpa⟩
      exact hbad ⟨p, hp, a+1, mem_image_of_mem _ ha, by omega⟩
  have hc : (missed Q L U C).card ≤ (missed P L U B).card + 1 :=
    (card_le_card hsub).trans ((card_insert_le ..).trans (Nat.add_le_add_right card_image_le 1))
  refine ⟨C, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    exact (hB b hb).trans (Nat.le_succ b)
  · have hs : (C.card : ℝ) ≤ B.card := by exact_mod_cast (card_image_le (s := B) (f := Nat.succ))
    nlinarith [sq_nonneg ((2 ^ j : ℕ) : ℝ)]
  · have hc' : ((missed Q L U C).card : ℝ) ≤ (missed P L U B).card + 1 := by exact_mod_cast hc
    change ((missed P L U B).card : ℝ) ≤ e / 2 * W j at hex
    change ((missed Q L U C).card : ℝ) ≤ e * W j
    linarith

lemma parity_equiv : H1 ↔ H2 := by
  have hd : Blocks Even ↔ Blocks Odd := ⟨transfer (fun n h => by
    rw [Nat.odd_iff] at h
    rw [Nat.even_iff]
    omega), transfer (fun n h => by
    rw [Nat.even_iff] at h
    rw [Nat.odd_iff]
    omega)⟩
  simpa only [Blocks, H1, H2, missed, covered, W, T] using hd

lemma global_of_even (h : H1) : type_of% @Erdos32.erdos_32 :=
  OMA.R_Erdos32_erdos_32_R1.main h (parity_equiv.mp h)

def ExactBlocks : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∃ B : Finset ℕ,
    (∀ a ∈ B, T j ≤ a) ∧ (B.card : ℝ) ≤ ε * W j ∧
    ∀ n ∈ Ico (T (j+1)) (T (j+2)), covered B n

lemma exact_of_global (h : type_of% @Erdos32.erdos_32) : ExactBlocks := by
  classical
  obtain ⟨A, hA, hthin⟩ := h
  obtain ⟨K, hK⟩ := eventually_atTop.mp hA
  intro e he
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hthin.bound (show 0 < e / 32 by positivity))
  filter_upwards [eventually_ge_atTop (max K M), room (half_pos he)] with j hj hr
  let t := T j
  let U := T (j+2)
  let S := (Icc 1 U).filter (· ∈ A)
  let B := (insert 0 S).image (t + ·)
  have hjt : j ≤ t := strictMono_two_pow_two_pow.id_le j
  have hMU : M ≤ U := (le_max_right K M).trans (hj.trans ((Nat.le_add_right j 2).trans
    (strictMono_two_pow_two_pow.id_le (j+2))))
  have hKj : K ≤ t := (le_max_left K M).trans (hj.trans hjt)
  have hlog : Real.log (U : ℝ) = ((2^j : ℕ) : ℝ) * (4 * Real.log 2) := by
    dsimp [U,T]
    push_cast
    rw [Real.log_pow, pow_add]
    push_cast
    ring
  have hnon : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hconst : (4 * Real.log 2)^2 ≤ 16 := by
    nlinarith [mul_nonneg hnon.le (sub_nonneg.mpr hle)]
  have hbound := hM U hMU
  change ‖(S.card : ℝ)‖ ≤ (e / 32) * ‖(Real.log (U : ℝ))^2‖ at hbound
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _),
    hlog, mul_pow] at hbound
  have hS : (S.card : ℝ) ≤ (e / 2) * W j := by
    calc
      _ ≤ (e / 32) * (W j * (4 * Real.log 2)^2) := hbound
      _ ≤ (e / 32) * (W j * 16) := by gcongr
      _ = _ := by ring
  have hcard : B.card ≤ S.card + 1 := card_image_le.trans (card_insert_le _ S)
  refine ⟨B, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    omega
  · have hc : (B.card : ℝ) ≤ S.card + 1 := by exact_mod_cast hcard
    linarith
  · intro n hn
    obtain ⟨hnl, hnu⟩ := mem_Ico.mp hn
    have hlo : T (j+1) = t * t := by simp [T,t,pow_succ,mul_two,pow_add]
    have ht : 2 ≤ t := strictMono_two_pow_two_pow.monotone (Nat.zero_le j)
    have hnt : t + K ≤ n := by rw [hlo] at hnl; nlinarith
    obtain ⟨p, hp, a, ha, hpa⟩ := hK (n - t) (by omega)
    have haS : a ∈ insert 0 S := by
      by_cases hzero : a = 0
      · exact mem_insert.mpr (Or.inl hzero)
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ha⟩)
    exact ⟨p, hp, t+a, mem_image_of_mem _ haS, by omega⟩

lemma blocks_of_exact (P : ℕ → Prop) (h : ExactBlocks) : Blocks P := by
  intro e he
  filter_upwards [h e he] with j hj
  obtain ⟨B, hlo, hcard, hcov⟩ := hj
  refine ⟨B, hlo, hcard, ?_⟩
  have hz : missed P (T (j+1)) (T (j+2)) B = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨hi, _, hbad⟩ := (mem_filter.mp (by exact hn : n ∈ (Ico (T (j+1)) (T (j+2))).filter (fun n => P n ∧ ¬ covered B n)))
    exact hbad (hcov n hi)
  change ((missed P (T (j+1)) (T (j+2)) B).card : ℝ) ≤ e * W j
  rw [hz, card_empty, Nat.cast_zero]
  exact mul_nonneg he.le (sq_nonneg _)

lemma even_of_exact (h : ExactBlocks) : H1 := by
  simpa only [H1, Blocks, missed, covered, T, W] using blocks_of_exact Even h

lemma even_iff_exact : H1 ↔ ExactBlocks := ⟨fun h => exact_of_global (global_of_even h), even_of_exact⟩
lemma even_iff_global : H1 ↔ (type_of% @Erdos32.erdos_32) :=
  ⟨global_of_even, fun h => even_of_exact (exact_of_global h)⟩

lemma repair_even (T : ℕ) (B S : Finset ℕ)
    (hB : ∀ a ∈ B, T ≤ a) (hS : ∀ n ∈ S, T+3 ≤ n ∧ Even n) :
    ∃ C : Finset ℕ, (∀ a ∈ C, T ≤ a ∧ Odd a) ∧
      C.card ≤ B.card + (S.filter (fun n => ¬ covered B n)).card ∧
      ∀ n ∈ S, covered C n := by
  classical
  let g (a : ℕ) := if Odd a then a else a-1
  let kept := (B.image g).filter (fun b => T ≤ b ∧ Odd b)
  let E := S.filter (fun n => ¬ covered B n)
  let patches := E.image (fun n => n-3)
  refine ⟨kept ∪ patches, ?_, ?_, ?_⟩
  · intro a ha
    rcases mem_union.mp ha with h | h
    · exact (mem_filter.mp h).2
    · obtain ⟨n, hn, rfl⟩ := mem_image.mp h
      obtain ⟨hlo, heven⟩ := hS n (mem_filter.mp hn).1
      rw [Nat.even_iff] at heven
      exact ⟨by omega, Nat.odd_iff.mpr (by omega)⟩
  · exact (card_union_le ..).trans (Nat.add_le_add
      ((card_filter_le ..).trans card_image_le) card_image_le)
  · intro n hn
    obtain ⟨hlo, heven⟩ := hS n hn
    rw [Nat.even_iff] at heven
    by_cases hc : covered B n
    · obtain ⟨p, hp, a, ha, hpa⟩ := hc
      have hga : g a ∈ B.image g := mem_image_of_mem _ ha
      by_cases ho : Odd a
      · rw [show g a = a from if_pos ho] at hga
        exact ⟨p, hp, a, mem_union_left _ (mem_filter.mpr ⟨hga, hB a ha, ho⟩), hpa⟩
      · have hmod : a % 2 ≠ 1 := fun h => ho (Nat.odd_iff.mpr h)
        have hp2 : p = 2 := hp.eq_two_or_odd.resolve_right (by omega)
        rw [show g a = a-1 from if_neg ho] at hga
        have hok : T ≤ a-1 ∧ Odd (a-1) := ⟨by omega, Nat.odd_iff.mpr (by omega)⟩
        exact ⟨3, Nat.prime_three, a-1, mem_union_left _ (mem_filter.mpr ⟨hga, hok⟩), by omega⟩
    · have hnE : n ∈ E := mem_filter.mpr ⟨hn, hc⟩
      exact ⟨3, Nat.prime_three, n-3, mem_union_right _ (mem_image_of_mem _ hnE), by omega⟩

#print axioms parity_equiv
#print axioms even_iff_exact
#print axioms even_iff_global
#print axioms repair_even
end PrimeComplement32
