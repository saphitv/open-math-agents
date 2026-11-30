import OMAStatements.S_mo_513849

/-!
# Ternary palettes for triangle-free edge colorings

The ternary constant-weight construction and its rate are Theorem 3.1 of
Fabian Arevalo, https://fabianarevalo.com/chromatic-ramsey (2026). It addresses
the rate in Will Sawin's question, https://mathoverflow.net/questions/513849.
The remaining lemmas characterize the restriction imposed by complete binary
blocks that use the first differing coordinate to color every internal edge.
-/

open OMA.S_mo_513849
open scoped BigOperators
namespace PaletteRamsey

abbrev Word (k : ℕ) := Fin k → Fin 3
def palette {k : ℕ} (u : Word k) : Finset (Fin k) := Finset.univ.filter (fun i => u i = 2)
def layer (k t : ℕ) := {u : Word k // (palette u).card = t}


private def differenceIndex {k : ℕ} (hk : 0 < k) (s t : Finset (Fin k)) : Fin k :=
  if h : (s \ t).Nonempty then (s \ t).min' h else ⟨0, hk⟩

private theorem differenceIndex_spec {k : ℕ} (hk : 0 < k) {s t : Finset (Fin k)}
    (h : ¬ s ⊆ t) : differenceIndex hk s t ∈ s ∧ differenceIndex hk s t ∉ t := by
  have ht := Finset.sdiff_nonempty.mpr h
  unfold differenceIndex
  rw [dif_pos ht]
  exact Finset.mem_sdiff.mp (Finset.min'_mem _ _)

private def crossSide {k : ℕ} (a b : Fin k) (x y : Fin 3) : Fin k :=
  if x = y then min a b else max a b

private theorem crossSide_comm {k : ℕ} (a b : Fin k) (x y : Fin 3) :
    crossSide a b x y = crossSide b a y x := by
  by_cases h : x = y
  · subst y
    simp [crossSide, min_comm]
  · simp [crossSide, h, Ne.symm h, max_comm]

def cross {k : ℕ} (hk : 0 < k) (u v : Word k) : Fin k :=
  let a := differenceIndex hk (palette v) (palette u)
  let b := differenceIndex hk (palette u) (palette v)
  crossSide a b (u a) (v b)

private theorem ternary_eq_of_bit (x x' y : Fin 3) :
    x ≠ 2 → x' ≠ 2 → y ≠ 2 → ((x = y) ↔ (x' = y)) → x' = x := by
  revert x x' y
  decide

theorem cross_exists (k : ℕ) (hk : 0 < k) :
    ∃ C : Word k → Word k → Fin k, ∀ u v,
      (¬ palette u ⊆ palette v) → (¬ palette v ⊆ palette u) →
      C u v = C v u ∧ ((u (C u v) = 2) ↔ v (C u v) ≠ 2) ∧
        (∀ u', palette u' = palette u → C u' v = C u v →
          u (C u v) ≠ 2 → u' (C u v) = u (C u v)) := by
  refine ⟨cross hk, ?_⟩
  intro u v huv hvu
  let a := differenceIndex hk (palette v) (palette u)
  let b := differenceIndex hk (palette u) (palette v)
  have ha : v a = 2 ∧ u a ≠ 2 := by
    simpa [palette, a] using differenceIndex_spec hk hvu
  have hb : u b = 2 ∧ v b ≠ 2 := by
    simpa [palette, b] using differenceIndex_spec hk huv
  have hab : a ≠ b := fun e => ha.2 (e ▸ hb.1)
  change crossSide a b (u a) (v b) = crossSide b a (v b) (u a) ∧ _
  refine ⟨crossSide_comm .., ?_, ?_⟩
  · change (u (crossSide a b (u a) (v b)) = 2 ↔ v (crossSide a b (u a) (v b)) ≠ 2)
    rcases lt_or_gt_of_ne hab with h | h <;>
      by_cases e : u a = v b <;>
      simp [crossSide, e, h.le, ha, hb]
  · intro u' hp he hc
    have ha' : u' a ≠ 2 := by
      have h : a ∉ palette u' := by
        rw [hp]
        simpa [palette] using ha.2
      simpa [palette] using h
    simp only [cross, hp] at he
    change crossSide a b (u' a) (v b) = crossSide a b (u a) (v b) at he
    change u (crossSide a b (u a) (v b)) ≠ 2 at hc
    change u' (crossSide a b (u a) (v b)) = u (crossSide a b (u a) (v b))
    have hequiv : (u a = v b) ↔ (u' a = v b) := by
      rcases lt_or_gt_of_ne hab with h | h <;>
        by_cases e : u a = v b <;> by_cases e' : u' a = v b <;>
        simp_all [crossSide, h.le]
    have heqa := ternary_eq_of_bit (u a) (u' a) (v b) ha.2 ha' hb.2 hequiv
    rcases lt_or_gt_of_ne hab with h | h <;> by_cases e : u a = v b <;>
      simp_all [crossSide, h.le]

private def differences {k : ℕ} (u v : Word k) :=
  Finset.univ.filter (fun i => u i ≠ v i)

private def firstDifference {k : ℕ} (hk : 0 < k) (s : Finset (Fin k)) : Fin k :=
  if h : s.Nonempty then s.min' h else ⟨0, hk⟩

private theorem differences_comm {k : ℕ} (u v : Word k) :
    differences u v = differences v u := by
  ext i
  simp [differences, ne_comm]

private theorem firstDifference_spec {k : ℕ} (hk : 0 < k) {u v : Word k} (h : u ≠ v) :
    let i := firstDifference hk (differences u v)
    u i ≠ v i := by
  have hex : (differences u v).Nonempty := by
    by_contra hn
    apply h
    funext i
    by_contra hne
    exact hn ⟨i, by simp [differences, hne]⟩
  dsimp only
  rw [firstDifference, dif_pos hex]
  exact (Finset.mem_filter.mp ((differences u v).min'_mem hex)).2

private theorem binary_triangle_impossible (x y z : Fin 3) (hx : x ≠ 2) (hy : y ≠ 2)
    (hz : z ≠ 2) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) : False := by
  revert x y z
  decide

theorem antichain_good {k : ℕ} (hk : 0 < k) (S : Finset (Word k))
    (hS : ∀ u ∈ S, ∀ v ∈ S, palette u ≠ palette v → ¬ palette u ⊆ palette v) :
    Good 3 k S.card := by
  classical
  obtain ⟨C, hC⟩ := cross_exists k hk
  let w (a : Fin S.card) : Word k := (S.equivFin.symm a).val
  have hw : Function.Injective w := Subtype.val_injective.comp S.equivFin.symm.injective
  have hwS (a : Fin S.card) : w a ∈ S := (S.equivFin.symm a).property
  let p (a : Fin S.card) := palette (w a)
  have cross (a b : Fin S.card) (h : p a ≠ p b) :=
    hC (w a) (w b) (hS _ (hwS a) _ (hwS b) h) (hS _ (hwS b) _ (hwS a) h.symm)
  let c (a b : Fin S.card) :=
    if p a = p b then firstDifference hk (differences (w a) (w b)) else C (w a) (w b)
  have symm (a b : Fin S.card) : c a b = c b a := by
    by_cases h : p a = p b
    · simp only [c, if_pos h, if_pos h.symm, differences_comm (w a) (w b)]
    · simpa only [c, if_neg h, if_neg (Ne.symm h)] using (cross a b h).1
  have internal {a b : Fin S.card} {i : Fin k} (hab : a ≠ b) (hp : p a = p b)
      (he : c a b = i) : w a i ≠ w b i ∧ w a i ≠ 2 ∧ w b i ≠ 2 := by
    have hd : w a i ≠ w b i := by
      rw [← he]
      simpa only [c, if_pos hp] using firstDifference_spec hk (hw.ne hab)
    have hm : i ∈ p a ↔ i ∈ p b := by rw [hp]
    have ht : w a i = 2 ↔ w b i = 2 := by simpa [p, palette] using hm
    exact ⟨hd, fun h => hd (h.trans (ht.mp h).symm), fun h => hd ((ht.mpr h).trans h.symm)⟩
  have externalEdge {a b : Fin S.card} {i : Fin k} (hp : p a ≠ p b)
      (he : c a b = i) : (w a i = 2 ↔ w b i ≠ 2) := by
    have hc : C (w a) (w b) = i := by simpa only [c, if_neg hp] using he
    simpa only [hc] using (cross a b hp).2.1
  have mixed {a b d : Fin S.card} {i : Fin k} (hab : a ≠ b) (hp : p a = p b)
      (hq : p a ≠ p d) (eab : c a b = i) (ead : c a d = i) (ebd : c b d = i) : False := by
    obtain ⟨hd, ha, _⟩ := internal hab hp eab
    have hq' : p b ≠ p d := hp ▸ hq
    have had : C (w a) (w d) = i := by simpa only [c, if_neg hq] using ead
    have hbd : C (w b) (w d) = i := by simpa only [c, if_neg hq'] using ebd
    have ha' : w a (C (w a) (w d)) ≠ 2 := had ▸ ha
    have same := (cross a d hq).2.2 (w b) hp.symm (hbd.trans had.symm) ha'
    rw [had] at same
    exact hd same.symm
  refine ⟨c, symm, ?_, ?_⟩
  · rintro i a b d hab hbd had ⟨eab, ebd, ead⟩
    by_cases hp : p a = p b
    · by_cases hq : p a = p d
      · obtain ⟨ab, ha, hb⟩ := internal hab hp eab
        obtain ⟨bd, _, hd⟩ := internal hbd (hp.symm.trans hq) ebd
        exact binary_triangle_impossible _ _ _ ha hb hd ab bd (internal had hq ead).1
      · exact mixed hab hp hq eab ead ebd
    · by_cases hq : p a = p d
      · exact mixed had hq hp ead eab ((symm d b).trans ebd)
      · by_cases hr : p b = p d
        · exact mixed hbd hr (Ne.symm hp) ebd ((symm b a).trans eab) ((symm d a).trans ead)
        · have ab := externalEdge hp eab
          have ad := externalEdge hq ead
          have bd := externalEdge hr ebd
          tauto
  · intro i
    refine ⟨fun a => w a i, ?_⟩
    intro a b hab he
    by_cases hp : p a = p b
    · exact (internal hab hp he).1
    · have hm := externalEdge hp he
      intro h
      change w a i = w b i at h
      rw [h] at hm
      tauto


private def fillPalette {k : ℕ} (s : Finset (Fin k)) (f : {i // i ∉ s} → Fin 2) :
    Word k := fun i => if h : i ∈ s then 2 else (f ⟨i, h⟩).castSucc

private theorem palette_fillPalette {k : ℕ} (s : Finset (Fin k))
    (f : {i // i ∉ s} → Fin 2) : palette (fillPalette s f) = s := by
  ext i
  by_cases hi : i ∈ s
  · simp [palette, fillPalette, hi]
  · have hn : (f ⟨i, hi⟩).castSucc ≠ (2 : Fin 3) := Fin.castSucc_ne_last _
    simp [palette, fillPalette, hi, hn]

private def lowColor {k : ℕ} (u : Word k) (i : {i // i ∉ palette u}) : Fin 2 :=
  ⟨(u i).val, by
    have hn : u i ≠ 2 := by simpa [palette] using i.property
    have ht := (u i).isLt
    have : (u i).val ≠ 2 := fun h => hn (Fin.ext h)
    omega⟩

private theorem fillPalette_lowColor {k : ℕ} (u : Word k) :
    fillPalette (palette u) (lowColor u) = u := by
  funext i
  by_cases h : i ∈ palette u
  · have hi : u i = 2 := by simpa [palette] using h
    simp [fillPalette, h, hi]
  · simp [fillPalette, h, lowColor]

theorem layer_card (k t : ℕ) : Nat.card (layer k t) = k.choose t * 2 ^ (k-t) := by
  classical
  let S := {s : Finset (Fin k) // s.card = t}
  let C (s : S) := {i : Fin k // i ∉ s.val} → Fin 2
  let fill : (Σ s : S, C s) → layer k t := fun ⟨s,f⟩ =>
    ⟨fillPalette s.val f, by rw [palette_fillPalette, s.property]⟩
  have hfill : Function.Bijective fill := by
    constructor
    · rintro ⟨s,f⟩ ⟨s',g⟩ heq
      have hu : fillPalette s.val f = fillPalette s'.val g := congrArg Subtype.val heq
      have hs : s = s' := Subtype.ext (by simpa only [palette_fillPalette] using congrArg palette hu)
      subst s'
      have hf : f = g := by
        funext i
        apply Fin.ext
        have := congrArg (fun (u : Word k) => (u i).val) hu
        simpa [fillPalette, i.property] using this
      subst g
      rfl
    · rintro ⟨u, hu⟩
      exact ⟨⟨⟨palette u, hu⟩, lowColor u⟩, Subtype.ext (fillPalette_lowColor u)⟩
  have hC (s : S) : Nat.card (C s) = 2 ^ (k-t) := by
    change Nat.card ({i : Fin k // i ∉ s.val} → Fin 2) = _
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_subtype_compl]
    simp [s.property]
  rw [← Nat.card_congr (Equiv.ofBijective fill hfill), Nat.card_sigma]
  simp only [hC, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change Fintype.card {s : Finset (Fin k) // s.card = t} * _ = _
  rw [Fintype.card_finset_len, Fintype.card_fin]

theorem exists_large_layer (k : ℕ) : ∃ t ≤ k, 3 ^ k ≤ (k+1) * Nat.card (layer k t) := by
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image (Finset.range (k + 1))
    (fun i => Nat.card (layer k i)) (by simp)
  refine ⟨t, Nat.le_of_lt_succ (Finset.mem_range.mp ht), ?_⟩
  calc
    3 ^ k = ∑ i ∈ Finset.range (k + 1), Nat.card (layer k i) := by
      simpa [layer_card, mul_comm] using (add_pow (1 : ℕ) 2 k)
    _ ≤ ∑ _i ∈ Finset.range (k + 1), Nat.card (layer k t) :=
      Finset.sum_le_sum hmax
    _ = _ := by simp

/-- Encoding every vertex by its proper color in each of the k color classes gives
an injective word of length k. -/
theorem good_bound {j k n : ℕ} (h : Good j k n) : n ≤ j ^ k := by
  obtain ⟨c, _, _, hcolors⟩ := h
  choose f hf using hcolors
  let encode (x : Fin n) (i : Fin k) := f i x
  have hinj : Function.Injective encode := by
    intro a b heq
    by_contra hab
    exact hf (c a b) a b hab rfl (congrFun heq (c a b))
  simpa using Fintype.card_le_of_injective encode hinj

theorem good_le_F {j k n : ℕ} (h : Good j k n) : n ≤ F j k :=
  le_csSup ⟨j ^ k, fun _ h => good_bound h⟩ h

theorem F_upper (j k : ℕ) : F j k ≤ j ^ k := by
  apply csSup_le'
  exact fun _ h => good_bound h

/-- The entire constant-palette-size layer admits a coloring. -/
theorem layer_good (k t : ℕ) (hk : 0 < k) : Good 3 k (Nat.card (layer k t)) := by
  classical
  let S := Finset.univ.filter (fun u : Word k => (palette u).card = t)
  have hcount : Nat.card (layer k t) = S.card := by
    let e : layer k t ≃ ↥S :=
      Equiv.subtypeEquivRight (by intro u; simp [S])
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hcount]
  apply antichain_good hk S
  intro u hu v hv hneq hsub
  have hu' : (palette u).card = t := (Finset.mem_filter.mp hu).2
  have hv' : (palette v).card = t := (Finset.mem_filter.mp hv).2
  exact hneq (Finset.eq_of_subset_of_card_le hsub (by omega))

/-- Arevalo's ternary layer bound (Theorem 3.1). -/
theorem ternary_layer_lower (k t : ℕ) (hk : 0 < k) :
    k.choose t * 2 ^ (k-t) ≤ F 3 k := by
  rw [← layer_card]
  exact good_le_F (layer_good k t hk)

theorem ternary_polynomial_loss (k : ℕ) (hk : 0 < k) :
    3 ^ k ≤ (k+1) * F 3 k := by
  obtain ⟨t, _, ht⟩ := exists_large_layer k
  exact ht.trans (Nat.mul_le_mul_left _ (good_le_F (layer_good k t hk)))

open Filter Topology in
theorem ternary_log_rate :
    Tendsto (fun k : ℕ => Real.log (F 3 k : ℝ) / k) atTop (𝓝 (Real.log 3)) := by
  have hlim : Tendsto (fun k : ℕ => Real.log ((k : ℝ) + 1) / k) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      exact Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have hh : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h1 := h0.comp hh
    have h2 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / k) atTop (𝓝 1) := by
      have hz : Tendsto (fun k : ℕ => (1:ℝ) / k) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      apply (tendsto_congr' _).mp (show Tendsto (fun k : ℕ => 1 + (1:ℝ) / k) atTop (𝓝 1) by simpa using tendsto_const_nhds.add hz)
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      field_simp
    have hprod := h1.mul h2
    rw [zero_mul] at hprod
    apply hprod.congr'
    filter_upwards [eventually_ge_atTop 1] with k hk
    dsimp [Function.comp_def]
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (f := fun k : ℕ => Real.log (F 3 k : ℝ) / k)
    (show Tendsto (fun k : ℕ => Real.log 3 - Real.log ((k:ℝ)+1)/k) atTop _ by simpa using tendsto_const_nhds.sub hlim)
    tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hb : (3:ℝ)^k ≤ ((k:ℝ)+1) * F 3 k := by exact_mod_cast ternary_polynomial_loss k (by omega)
    have hfn : 0 < F 3 k := Nat.pos_of_ne_zero (fun he => by simpa [he] using ternary_polynomial_loss k (by omega))
    have hf : (0:ℝ) < F 3 k := by exact_mod_cast hfn
    have hl := Real.log_le_log (by positivity) hb
    rw [Real.log_pow, Real.log_mul (by positivity) hf.ne'] at hl
    apply (le_div_iff₀ hk').mpr
    rw [sub_mul, div_mul_cancel₀ _ hk'.ne']
    linarith
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hfn : 0 < F 3 k := Nat.pos_of_ne_zero (fun he => by simpa [he] using ternary_polynomial_loss k (by omega))
    have hf : (0:ℝ) < F 3 k := by exact_mod_cast hfn
    have hu : (F 3 k : ℝ) ≤ (3:ℝ)^k := by exact_mod_cast F_upper 3 k
    have hl := Real.log_le_log hf hu
    rw [Real.log_pow] at hl
    exact (div_le_iff₀ hk').mpr (by linarith)

open Filter Topology in
theorem ternary_growth_rate :
    Tendsto (fun k : ℕ => (F 3 k : ℝ) ^ (1 / (k : ℝ))) atTop (𝓝 3) := by
  have h := Real.continuous_exp.continuousAt.tendsto.comp ternary_log_rate
  rw [Real.exp_log (by norm_num : (0:ℝ) < 3)] at h
  apply (tendsto_congr' _).mp h
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hf : 0 < F 3 k := Nat.pos_of_ne_zero (fun he => by simpa [he] using ternary_polynomial_loss k (by omega))
  rw [Real.rpow_def_of_pos (by exact_mod_cast hf : (0:ℝ) < F 3 k)]
  simp [div_eq_mul_inv]

/-- Any way of coloring the edges from one extra vertex to a full binary cube
creates a monochromatic triangle if the cube's edges use the first differing
coordinate and the extra edges must use the same coordinate palette. -/
theorem first_difference_saturated (d : ℕ) (star : (Fin d → Bool) → Fin d) :
    ∃ u v : Fin d → Bool, ∃ i : Fin d, star u = i ∧ star v = i ∧
      u i ≠ v i ∧ ∀ j < i, u j = v j := by
  induction d with
  | zero => exact Fin.elim0 (star (fun _ => false))
  | succ d ih =>
    classical
    let ext (b : Bool) (x : Fin d → Bool) : Fin (d+1) → Bool := Fin.cons b x
    by_cases h : (∃ x, star (ext false x) = 0) ∧ (∃ x, star (ext true x) = 0)
    · obtain ⟨⟨u, hu⟩, v, hv⟩ := h
      exact ⟨ext false u, ext true v, 0, hu, hv, by simp [ext], by simp⟩
    · have emptyHalf : ∃ b : Bool, ∀ x, star (ext b x) ≠ 0 := by
        by_cases h0 : ∃ x, star (ext false x) = 0
        · exact ⟨true, fun x hx => h ⟨h0, x, hx⟩⟩
        · exact ⟨false, fun x hx => h0 ⟨x, hx⟩⟩
      obtain ⟨b, hb⟩ := emptyHalf
      have hs (x : Fin d → Bool) := Fin.exists_succ_eq_of_ne_zero (hb x)
      choose next hnext using hs
      obtain ⟨u,v,i,hu,hv,hne,hearly⟩ := ih next
      refine ⟨ext b u, ext b v, i.succ, (hnext u).symm.trans (congrArg Fin.succ hu),
        (hnext v).symm.trans (congrArg Fin.succ hv), ?_, ?_⟩
      · simpa [ext] using hne
      · intro j
        refine Fin.cases (by simp [ext]) (fun a ha => ?_) j
        simpa [ext] using hearly a (Fin.succ_lt_succ_iff.mp ha)

/-- If the ternary labels of a new vertex agree with a full first-difference
binary cube outside its free coordinates, no proper choice of edge colors
can attach the vertex while keeping every color triangle-free. This applies
to comparable palettes when each palette includes all its binary words. -/
theorem nested_palette_obstruction {d k : ℕ} (I : Fin d → Fin k)
    (X : (Fin d → Bool) → Word k) (z : Word k) (C : Word k → Word k → Fin k)
    (fixed : ∀ u i, i ∉ Set.range I → X u i = z i)
    (proper : ∀ u, X u (C (X u) z) ≠ z (C (X u) z))
    (first : ∀ u v i, u i ≠ v i → (∀ j < i, u j = v j) → C (X u) (X v) = I i) :
    ∃ u v : Fin d → Bool, u ≠ v ∧ C (X u) z = C (X v) z ∧
      C (X u) (X v) = C (X u) z := by
  classical
  have h (u : Fin d → Bool) : ∃ i, I i = C (X u) z := by
    by_contra hn
    exact proper u (fixed u _ hn)
  choose star hstar using h
  obtain ⟨u,v,i,hu,hv,hne,hearly⟩ := first_difference_saturated d star
  have h1 : C (X u) z = I i := (hstar u).symm.trans (congrArg I hu)
  have h2 : C (X v) z = I i := (hstar v).symm.trans (congrArg I hv)
  exact ⟨u, v, fun eq => hne (congrFun eq i), h1.trans h2.symm, (first u v i hne hearly).trans h1.symm⟩


/-- Necessity of the antichain hypothesis if all binary completions of each
allowed palette are present and each full block uses first differences.
Edges between blocks may follow any rule respecting the ternary labels. -/
theorem full_blocks_antichain {k : ℕ} (A : Finset (Finset (Fin k)))
    (C : Word k → Word k → Fin k)
    (proper : ∀ u v, palette u ∈ A → palette v ∈ A → u ≠ v → u (C u v) ≠ v (C u v))
    (triangle : ∀ u v z, palette u ∈ A → palette v ∈ A → palette z ∈ A →
      u ≠ v → u ≠ z → v ≠ z → C u v = C u z → C v z ≠ C u z)
    (first : ∀ u v, palette u ∈ A → palette v = palette u →
      ∀ i, u i ≠ v i → (∀ j < i, u j = v j) → C u v = i) :
    IsAntichain (· ⊆ ·) (A : Set (Finset (Fin k))) := by
  classical
  intro P hP Q hQ hne hPQ
  change P ∈ A at hP
  change Q ∈ A at hQ
  let D := Q \ P
  let e := D.orderIsoOfFin rfl
  let I : Fin D.card → Fin k := fun i => (e i).val
  have bits : Function.Injective (fun b : Bool => if b then (1 : Fin 3) else 0) := by decide
  let X (u : Fin D.card → Bool) : Word k := fun i =>
    if h : i ∈ D then if u (e.symm ⟨i,h⟩) then 1 else 0 else if i ∈ P then 2 else 0
  let z : Word k := fun i => if i ∈ Q then 2 else 0
  have valI (u : Fin D.card → Bool) (i) : X u (I i) = (if u i then 1 else 0) := by
    simp [X, I, (e i).property]
  have hx (u) : palette (X u) = P := by
    ext i
    by_cases h : i ∈ D
    · have hi : i ∉ P := (Finset.mem_sdiff.mp h).2
      cases hbit : u (e.symm ⟨i,h⟩) <;> simp [palette, X, h, hi, hbit]
    · by_cases hh : i ∈ P <;> simp [palette, X, h, hh]
  have hz : palette z = Q := by
    ext i
    by_cases hi : i ∈ Q <;> simp [palette, z, hi]
  have nxz (u) : X u ≠ z := fun hh => hne ((hx u).symm.trans ((congrArg palette hh).trans hz))
  have hinj : Function.Injective X := by
    intro u v h
    funext i
    apply bits
    simpa only [valI] using congrFun h (I i)
  have fixed (u i) (h : i ∉ Set.range I) : X u i = z i := by
    have hd : i ∉ D := fun hi => h ⟨e.symm ⟨i,hi⟩, by simp [I]⟩
    have same : i ∈ P ↔ i ∈ Q := ⟨fun hi => hPQ hi, fun hi => by
      by_contra hn
      exact hd (Finset.mem_sdiff.mpr ⟨hi,hn⟩)⟩
    simp only [X, z, dif_neg hd, same]
  have fst (u v : Fin D.card → Bool) (i : Fin D.card) (huv : u i ≠ v i)
      (he : ∀ j < i, u j = v j) : C (X u) (X v) = I i := by
    apply first _ _ (by simpa only [hx] using hP) (by rw [hx,hx])
    · rw [valI,valI]
      exact fun h => huv (bits h)
    · intro j hj
      by_cases h : j ∈ D
      · let a := e.symm ⟨j,h⟩
        have hja : I a = j := by simp [a, I]
        have hai : a < i := e.lt_iff_lt.mp (show (e a).val < (e i).val by
          change I a < I i
          simpa [hja] using hj)
        rw [← hja, valI, valI, he a hai]
      · simp [X,h]
  obtain ⟨u,v,huv,h1,h2⟩ := nested_palette_obstruction I X z C fixed
    (fun u => proper _ _ (by simpa only [hx] using hP) (by simpa only [hz] using hQ) (nxz u)) fst
  exact triangle _ _ _ (by simpa only [hx] using hP) (by simpa only [hx] using hP)
    (by simpa only [hz] using hQ) (hinj.ne huv) (nxz u) (nxz v) h2 h1.symm

/-- The weighted LYM bound for full ternary palettes. Its left side is the
number of vertices, since palette P has two choices at each free coordinate. -/
theorem full_block_bound {k : ℕ} (A : Finset (Finset (Fin k)))
    (hA : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin k)))) :
    ∃ t ≤ k, ∑ P ∈ A, 2 ^ (k-P.card) ≤ k.choose t * 2 ^ (k-t) := by
  classical
  obtain ⟨t,ht,hm⟩ := Finset.exists_max_image (Finset.range (k+1))
    (fun i => k.choose i * 2 ^ (k-i)) (by simp)
  let M := k.choose t * 2 ^ (k-t)
  have hA' := Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜 := ℝ) hA
  simp only [Fintype.card_fin] at hA'
  have hp (P : Finset (Fin k)) : P.card ≤ k := by simpa using P.card_le_univ
  have hweight (P : Finset (Fin k)) : (2:ℝ)^(k-P.card) ≤ (M:ℝ) * (k.choose P.card : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by exact_mod_cast Nat.choose_pos (hp P))]
    have hh := hm P.card (Finset.mem_range.mpr (Nat.lt_succ_of_le (hp P)))
    change k.choose P.card * 2 ^ (k-P.card) ≤ M at hh
    rw [mul_comm]
    exact_mod_cast hh
  refine ⟨t, by simpa using ht, ?_⟩
  change ∑ P ∈ A, 2 ^ (k-P.card) ≤ M
  have hbound : ∑ P ∈ A, (2:ℝ) ^ (k-P.card) ≤ (M:ℝ) := calc
    _ ≤ ∑ P ∈ A, (M:ℝ) * (k.choose P.card : ℝ)⁻¹ := Finset.sum_le_sum (fun P _ => hweight P)
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ (M:ℝ) := by simpa using mul_le_mul_of_nonneg_left hA' (show 0 ≤ (M:ℝ) by positivity)
  exact_mod_cast hbound

theorem block_family_card {k : ℕ} (A : Finset (Finset (Fin k))) :
    Nat.card {u : Word k // palette u ∈ A} = ∑ P ∈ A, 2 ^ (k-P.card) := by
  classical
  let dec : {u : Word k // palette u ∈ A} ≃ (Σ P : ↥A, {u : Word k // palette u = P.val}) :=
    { toFun := fun u => ⟨⟨palette u.val,u.property⟩,u.val,rfl⟩
      invFun := fun ⟨P,u⟩ => ⟨u.val, by rw [u.property]; exact P.property⟩
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨⟨P,hP⟩,u,hu⟩; change palette u = P at hu; subst P; rfl }
  have cnt (P : Finset (Fin k)) : Nat.card {u : Word k // palette u = P} = 2 ^ (k-P.card) := by
    let f : ({i : Fin k // i ∉ P} → Fin 2) → {u : Word k // palette u = P} :=
      fun g => ⟨fillPalette P g, palette_fillPalette P g⟩
    have hf : Function.Bijective f := by
      constructor
      · intro g g' h
        funext i
        apply Fin.ext
        have hval := congrArg (fun u : {u : Word k // palette u = P} => (u.val i).val) h
        simpa [f,fillPalette,i.property] using hval
      · rintro ⟨u,hu⟩
        subst P
        exact ⟨lowColor u, Subtype.ext (fillPalette_lowColor u)⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_subtype_compl]
    simp
  rw [Nat.card_congr dec, Nat.card_sigma]
  simp only [cnt]
  exact Finset.sum_coe_sort A (fun P => 2 ^ (k-P.card))

private abbrev weight (k i : ℕ) := k.choose i * 2^(k-i)

private lemma weight_step {k i : ℕ} (hi : i < k) :
    2*(i+1)*weight k (i+1) = (k-i)*weight k i := by
  unfold weight
  have hp : 2^(k-i) = 2^(k-(i+1)) * 2 := by
    conv_lhs => rw [show k-i = (k-(i+1))+1 by omega, pow_succ]
  rw [hp]
  linear_combination (2*2^(k-(i+1))) * Nat.choose_succ_right_eq k i

/-- A uniform finite concentration bound. Near a mode there are at least r
consecutive layers with at least half the maximal weight. -/
theorem layer_concentration {k r : ℕ} (hr : 0 < r) (hk : 36*(r+1)^2 ≤ k) (i : ℕ) :
    r * (k.choose i * 2^(k-i)) ≤ 2 * 3^k := by
  obtain ⟨t,ht,hm⟩ := Finset.exists_max_image (Finset.range (k+1)) (weight k) (by simp)
  have ht' : t ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
  have hmax (a : ℕ) (ha : a ≤ k) := hm a (Finset.mem_range.mpr (Nat.lt_succ_of_le ha))
  have hmode : 3*t ≤ k+1 := by
    cases t with
    | zero => simp
    | succ l =>
      have hl : l < k := by omega
      have hpos : 0 < weight k (l+1) := Nat.mul_pos (Nat.choose_pos ht') (by positivity)
      have he := weight_step hl
      have hb := Nat.mul_le_mul_left (k-l) (hmax l hl.le)
      have h : 2*(l+1) ≤ k-l := (Nat.le_of_mul_le_mul_right (he.trans_le hb) hpos)
      omega
  have hrk : 10*r+10 ≤ k := by nlinarith
  have endFits : t+r ≤ k := by omega
  have slow (s : ℕ) (hs : s < r) :
      (2*r) * weight k (t+s) ≤ (2*r) * weight k (t+s+1) + weight k t := by
    let a := t+s
    have ha : a < k := by dsimp [a]; omega
    have ha3 : 3*a ≤ k + 1 + 3*r := by dsimp [a]; omega
    have coeff : (2*r-1)*(2*(a+1)) ≤ (2*r)*(k-a) := by
      have hr1 : 1 ≤ 2*r := by omega
      zify [hr1, ha.le] at hk ha3 hr ⊢
      nlinarith only [hk, hr, mul_nonneg (show (0:ℤ) ≤ 6*r-2 by omega)
        (show (0:ℤ) ≤ k+1+3*r-3*a by omega)]
    have step : (2*r-1) * weight k a ≤ 2*r * weight k (a+1) := by
      apply Nat.le_of_mul_le_mul_left (c := 2*(a+1)) _ (by positivity)
      calc
        _ = ((2*r-1)*(2*(a+1))) * weight k a := by ring
        _ ≤ (2*r) * ((k-a)*weight k a) := by
          simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (weight k a) coeff
        _ = _ := by rw [← weight_step ha]; ring
    have hm' := hmax a ha.le
    have e := congrArg (fun b : ℕ => b * weight k a) (Nat.sub_add_cancel (show 1 ≤ 2*r by omega))
    change 2*r*weight k a ≤ 2*r*weight k (a+1) + weight k t
    nlinarith only [step, hm', e]
  have loss (s : ℕ) (hs : s ≤ r) : (2*r)*weight k t ≤ (2*r)*weight k (t+s) + s * weight k t := by
    induction s with
    | zero => simp
    | succ s ih =>
      have hh := slow s (by omega)
      have hi := ih (by omega)
      rw [Nat.succ_mul s (weight k t)]
      change (2*r)*weight k t ≤ (2*r)*weight k (t+s+1) + (s*weight k t + weight k t)
      omega
  have half (s : ℕ) (hs : s < r) : weight k t ≤ 2 * weight k (t+s) := by
    have h := loss s hs.le
    have hh := Nat.mul_le_mul_right (weight k t) hs.le
    apply Nat.le_of_mul_le_mul_left (c := r) _ hr
    nlinarith only [h, hh]
  have total : ∑ a ∈ Finset.range (k+1), weight k a = 3^k := by
    simpa [weight, mul_comm] using (add_pow (1 : ℕ) 2 k).symm
  have sumle : ∑ s ∈ Finset.range r, weight k (t+s) ≤ 3^k := by
    have hp := Finset.sum_range_add (weight k) t r
    have hsub := Finset.sum_le_sum_of_subset (f := weight k) (Finset.range_mono (show t+r ≤ k+1 by omega))
    rw [total] at hsub
    omega
  have hsum := Finset.sum_le_sum (s := Finset.range r)
    (fun s hs => half s (Finset.mem_range.mp hs))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  by_cases hi : i ≤ k
  · exact (Nat.mul_le_mul_left r (hmax i hi)).trans (hsum.trans (Nat.mul_le_mul_left _ sumle))
  · simp [Nat.choose_eq_zero_of_lt (by omega : k < i)]

open Filter Topology in
/-- Full blocks with antichain palettes have zero asymptotic density among
ternary words. The preceding saturation theorem makes this bound necessary for
every complete-block construction using first differences internally. -/
theorem full_block_density_zero (A : (k : ℕ) → Finset (Finset (Fin k)))
    (hA : ∀ k, IsAntichain (· ⊆ ·) (A k : Set (Finset (Fin k)))) :
    Tendsto (fun k => (Nat.card {u : Word k // palette u ∈ A k} : ℝ) / (3:ℝ)^k)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨r, hr⟩ := exists_nat_gt (2/ε)
  have hr' : (0:ℝ) < r := lt_trans (by positivity : 0 < 2/ε) hr
  have hrNat : 0 < r := by exact_mod_cast hr'
  filter_upwards [eventually_ge_atTop (36*(r+1)^2)] with k hk
  obtain ⟨i, _, hi⟩ := full_block_bound (A k) (hA k)
  rw [← block_family_card] at hi
  have h := (Nat.mul_le_mul_left r hi).trans (layer_concentration hrNat hk i)
  have hreal : (r:ℝ) * Nat.card {u : Word k // palette u ∈ A k} ≤ 2 * (3:ℝ)^k := by exact_mod_cast h
  have hεr : 2 < (r:ℝ) * ε := (div_lt_iff₀ he).mp hr
  change dist (_ / _) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left (a := (r:ℝ)) _ hr'.le
  calc
    _ ≤ _ := hreal
    _ < ((r:ℝ)*ε) * (3:ℝ)^k := mul_lt_mul_of_pos_right hεr (by positivity)
    _ = _ := by ring

#print axioms antichain_good
#print axioms ternary_layer_lower
#print axioms ternary_polynomial_loss
#print axioms ternary_growth_rate
#print axioms first_difference_saturated
#print axioms nested_palette_obstruction
#print axioms full_blocks_antichain
#print axioms full_block_bound
#print axioms block_family_card
#print axioms layer_concentration
#print axioms full_block_density_zero

end PaletteRamsey
