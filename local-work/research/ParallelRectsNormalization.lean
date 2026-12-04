import FormalConjectures.Mathoverflow.«34145»

/-! The largest reciprocal rectangle must be an axis-aligned strip. -/

namespace OMA.ReciprocalRectangles

open Mathoverflow34145

/-- The span of the four values of an affine coordinate at the corners of a square. -/
private theorem span (z a b : ℝ) (h₀ : 0 ≤ z ∧ z ≤ 1)
    (h₁ : 0 ≤ z + a ∧ z + a ≤ 1) (h₂ : 0 ≤ z + b ∧ z + b ≤ 1)
    (h₃ : 0 ≤ z + a + b ∧ z + a + b ≤ 1) :
    |a| + |b| ≤ 1 := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]
    linarith only [h₀.1, h₃.2]
  · rw [abs_of_nonneg ha, abs_of_nonpos hb]
    linarith only [h₂.1, h₁.2]
  · rw [abs_of_nonpos ha, abs_of_nonneg hb]
    linarith only [h₁.1, h₂.2]
  · rw [abs_of_nonpos ha, abs_of_nonpos hb]
    linarith only [h₃.1, h₀.2]

private theorem corner {r : Rectangle} (hr : r.toSet ⊆ unitSquare)
    {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    rigidMotion r.start r.rotation (scale r.width r.height (x, y)) ∈ unitSquare :=
  hr ⟨_, ⟨(x, y), ⟨hx.1, hx.2, hy.1, hy.2⟩, rfl⟩, rfl⟩

/-- The two spans of a contained rectangle are at most the side of the square. -/
theorem projections {r : Rectangle} (hr : r.toSet ⊆ unitSquare) :
    |r.width * r.rotation.cos| + |r.height * r.rotation.sin| ≤ 1 ∧
    |r.width * r.rotation.sin| + |r.height * r.rotation.cos| ≤ 1 := by
  have h00 := corner hr (x := 0) (y := 0) (by norm_num) (by norm_num)
  have h10 := corner hr (x := 1) (y := 0) (by norm_num) (by norm_num)
  have h01 := corner hr (x := 0) (y := 1) (by norm_num) (by norm_num)
  have h11 := corner hr (x := 1) (y := 1) (by norm_num) (by norm_num)
  simp only [unitSquare, Set.mem_ofPred_eq, rigidMotion, scale,
    mul_zero, mul_one, zero_mul, sub_zero, add_zero] at h00 h10 h01 h11
  have hh := span r.start.1 (r.width * r.rotation.cos) (-(r.height * r.rotation.sin))
    ⟨h00.1, h00.2.1⟩ ⟨h10.1, h10.2.1⟩
    (by simpa only [sub_eq_add_neg] using And.intro h01.1 h01.2.1)
    (by simpa only [sub_eq_add_neg] using And.intro h11.1 h11.2.1)
  have hv := span r.start.2 (r.width * r.rotation.sin) (r.height * r.rotation.cos)
    ⟨h00.2.2.1, h00.2.2.2⟩ ⟨h10.2.2.1, h10.2.2.2⟩
    ⟨h01.2.2.1, h01.2.2.2⟩ ⟨h11.2.2.1, h11.2.2.2⟩
  exact ⟨by simpa only [abs_neg] using hh, hv⟩

private theorem smaller_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a)
    (hn : a^2 + b^2 = 1) (h : a + b / 2 ≤ 1) : b = 0 := by
  have hc : 0 ≤ a + b / 2 := by linarith
  have hs : (a + b / 2) ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr h) hc]
  have hm : b*b ≤ a*b := mul_le_mul_of_nonneg_right hba hb
  nlinarith [sq_nonneg b]

/-- The first reciprocal rectangle cannot be contained in the unit square at a
non-axis-aligned angle. The argument uses only its own containment. -/
theorem first_axis_aligned (c : Configuration)
    (hc : (c.rect 0).toSet ⊆ unitSquare) :
    (c.rect 0).rotation.sin = 0 ∨ (c.rect 0).rotation.cos = 0 := by
  let θ := (c.rect 0).rotation
  have hw : (c.rect 0).width = 1 := by norm_num [c.rect_width]
  have hh : (c.rect 0).height = 1/2 := by norm_num [c.rect_height]
  have hp := projections hc
  rw [hw, hh] at hp
  simp only [one_mul, abs_mul, abs_of_nonneg (show 0 ≤ (1/2 : ℝ) by norm_num)] at hp
  change |θ.cos| + 1/2 * |θ.sin| ≤ 1 ∧ |θ.sin| + 1/2 * |θ.cos| ≤ 1 at hp
  have hn : |θ.cos| ^ 2 + |θ.sin| ^ 2 = 1 := by
    simpa only [sq_abs] using θ.cos_sq_add_sin_sq
  rcases le_total |θ.sin| |θ.cos| with h|h
  · exact Or.inl (abs_eq_zero.mp
      (smaller_zero (abs_nonneg _) (abs_nonneg _) h hn (by linarith [hp.1])))
  · exact Or.inr (abs_eq_zero.mp
      (smaller_zero (abs_nonneg _) (abs_nonneg _) h (by linarith [hn]) (by linarith [hp.2])))

#print axioms projections
#print axioms first_axis_aligned

private theorem rect_mem {r : Rectangle} (u v : ℝ) :
    (u, v) ∈ r.toSet ↔
      ∃ x y : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
        r.start.1 + r.width*x*r.rotation.cos - r.height*y*r.rotation.sin = u ∧
        r.start.2 + r.width*x*r.rotation.sin + r.height*y*r.rotation.cos = v := by
  constructor
  · rintro ⟨_, ⟨⟨x,y⟩, h, rfl⟩, he⟩
    exact ⟨x, y, h.1, h.2.1, h.2.2.1, h.2.2.2,
      congrArg Prod.fst he, congrArg Prod.snd he⟩
  · rintro ⟨x,y,hx,hx',hy,hy',hu,hv⟩
    exact ⟨_, ⟨(x,y), ⟨hx,hx',hy,hy'⟩, rfl⟩, Prod.ext hu hv⟩

/-- Every contained first tile is a horizontal or vertical full-span strip
of thickness one half. The offset lies between zero and one half. -/
theorem first_is_strip (c : Configuration) (hc : (c.rect 0).toSet ⊆ unitSquare) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1/2 ∧
      ((c.rect 0).toSet = Set.Icc 0 1 ×ˢ Set.Icc t (t + 1/2) ∨
       (c.rect 0).toSet = Set.Icc t (t + 1/2) ×ˢ Set.Icc 0 1) := by
  let r := c.rect 0
  have hw : r.width = 1 := by norm_num [r, c.rect_width]
  have hh : r.height = 1/2 := by norm_num [r, c.rect_height]
  have h00 := corner hc (x := 0) (y := 0) (by norm_num) (by norm_num)
  have h11 := corner hc (x := 1) (y := 1) (by norm_num) (by norm_num)
  have hangle := first_axis_aligned c hc
  change r.rotation.sin = 0 ∨ r.rotation.cos = 0 at hangle
  have hnorm := r.rotation.cos_sq_add_sin_sq
  change rigidMotion r.start r.rotation (scale r.width r.height (0,0)) ∈ unitSquare at h00
  change rigidMotion r.start r.rotation (scale r.width r.height (1,1)) ∈ unitSquare at h11
  simp only [unitSquare, Set.mem_ofPred_eq, rigidMotion, scale, hw, hh, mul_zero, mul_one,
    zero_mul, sub_zero, add_zero] at h00 h11
  change ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1/2 ∧
      (r.toSet = Set.Icc 0 1 ×ˢ Set.Icc t (t + 1/2) ∨
       r.toSet = Set.Icc t (t + 1/2) ×ˢ Set.Icc 0 1)
  rcases hangle with hs | hc'
  · have hc₁ : r.rotation.cos = 1 ∨ r.rotation.cos = -1 := by
      have hp : (r.rotation.cos - 1)*(r.rotation.cos + 1) = 0 := by nlinarith only [hnorm, hs]
      rcases mul_eq_zero.mp hp with hp | hp
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hc₁ with hc₁ | hc₁
    · simp [hs, hc₁] at h11
      have hx : r.start.1 = 0 := by linarith only [h00.1, h11.2.1]
      refine ⟨r.start.2, h00.2.2.1, by linarith only [h11.2.2.2], Or.inl ?_⟩
      ext ⟨u,v⟩
      rw [rect_mem]
      simp only [Set.mem_prod, Set.mem_Icc, hw, hh, hs, hc₁, hx, one_mul, mul_one, mul_zero,
        sub_zero, zero_add, add_zero]
      constructor
      · rintro ⟨x,y,hx,hx',hy,hy',rfl,he⟩
        exact ⟨⟨hx,hx'⟩, by constructor <;> linarith⟩
      · rintro ⟨⟨hu,hu'⟩,hv,hv'⟩
        refine ⟨u, 2*(v-r.start.2), hu,hu',?_,?_,rfl,?_⟩ <;> linarith
    · simp [hs, hc₁, sub_eq_add_neg] at h11
      have hx : r.start.1 = 1 := by linarith only [h00.2.1, h11.1]
      refine ⟨r.start.2 - 1/2, by linarith only [h11.2.2.1],
        by linarith only [h00.2.2.2], Or.inl ?_⟩
      ext ⟨u,v⟩
      rw [rect_mem]
      simp only [Set.mem_prod, Set.mem_Icc, hw, hh, hs, hc₁, hx, one_mul, mul_neg, mul_one,
        mul_zero, sub_zero, add_zero]
      constructor
      · rintro ⟨x,y,hx,hx',hy,hy',he,he'⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rintro ⟨⟨hu,hu'⟩,hv,hv'⟩
        refine ⟨1-u, 2*(r.start.2-v), ?_,?_,?_,?_,?_,?_⟩ <;> linarith
  · have hs₁ : r.rotation.sin = 1 ∨ r.rotation.sin = -1 := by
      have hp : (r.rotation.sin - 1)*(r.rotation.sin + 1) = 0 := by nlinarith only [hnorm, hc']
      rcases mul_eq_zero.mp hp with hp | hp
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hs₁ with hs₁ | hs₁
    · simp [hc', hs₁] at h11
      have hy : r.start.2 = 0 := by linarith only [h00.2.2.1, h11.2.2.2]
      refine ⟨r.start.1 - 1/2, by linarith only [h11.1],
        by linarith only [h00.2.1], Or.inr ?_⟩
      ext ⟨u,v⟩
      rw [rect_mem]
      simp only [Set.mem_prod, Set.mem_Icc, hw, hh, hc', hs₁, hy, one_mul, mul_one, mul_zero,
        add_zero, zero_add]
      constructor
      · rintro ⟨x,y,hx,hx',hy,hy',he,rfl⟩
        exact ⟨⟨by linarith,by linarith⟩, hx,hx'⟩
      · rintro ⟨⟨hu,hu'⟩,hv,hv'⟩
        refine ⟨v, 2*(r.start.1-u), hv,hv',?_,?_,?_,rfl⟩ <;> linarith
    · simp [hc', hs₁, sub_eq_add_neg] at h11
      have hy : r.start.2 = 1 := by linarith only [h00.2.2.2, h11.2.2.1]
      refine ⟨r.start.1, h00.1, by linarith only [h11.2.1], Or.inr ?_⟩
      ext ⟨u,v⟩
      rw [rect_mem]
      simp only [Set.mem_prod, Set.mem_Icc, hw, hh, hc', hs₁, hy, one_mul, mul_neg, mul_one,
        mul_zero, add_zero]
      constructor
      · rintro ⟨x,y,hx,hx',hy,hy',he,he'⟩
        exact ⟨⟨by linarith,by linarith⟩, ⟨by linarith,by linarith⟩⟩
      · rintro ⟨⟨hu,hu'⟩,hv,hv'⟩
        refine ⟨1-v, 2*(u-r.start.1), ?_,?_,?_,?_,?_,?_⟩ <;> linarith

#print axioms first_is_strip


/-- Quarter-turn about the center of the unit square. -/
private def quarterTurn : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (1 - p.2, p.1)
  invFun p := (p.2, 1 - p.1)
  left_inv p := by
    apply Prod.ext
    · rfl
    · change 1 - (1 - p.2) = p.2
      ring
  right_inv p := by
    apply Prod.ext
    · change 1 - (1 - p.1) = p.1
      ring
    · rfl
  continuous_toFun := (continuous_const.sub continuous_snd).prodMk continuous_fst
  continuous_invFun := continuous_snd.prodMk (continuous_const.sub continuous_fst)

private theorem quarterTurn_mem (p : ℝ × ℝ) : quarterTurn p ∈ unitSquare ↔ p ∈ unitSquare := by
  change (0 ≤ 1 - p.2 ∧ 1 - p.2 ≤ 1 ∧ 0 ≤ p.1 ∧ p.1 ≤ 1) ↔
    (0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1)
  constructor
  · rintro ⟨h₀,h₁,h₂,h₃⟩
    exact ⟨h₂,h₃,by linarith,by linarith⟩
  · rintro ⟨h₀,h₁,h₂,h₃⟩
    exact ⟨by linarith,by linarith,h₀,h₁⟩

private theorem rotated_vertical (t : ℝ) :
    quarterTurn '' (Set.Icc t (t + 1/2) ×ˢ Set.Icc 0 1) =
      Set.Icc 0 1 ×ˢ Set.Icc t (t + 1/2) := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    change (t ≤ q.1 ∧ q.1 ≤ t + 1/2) ∧ (0 ≤ q.2 ∧ q.2 ≤ 1) at hq
    change (0 ≤ 1-q.2 ∧ 1-q.2 ≤ 1) ∧ (t ≤ q.1 ∧ q.1 ≤ t + 1/2)
    exact ⟨⟨by linarith [hq.2.2],by linarith [hq.2.1]⟩,hq.1⟩
  · intro hp
    refine ⟨quarterTurn.symm p, ?_, quarterTurn.apply_symm_apply p⟩
    change (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (t ≤ p.2 ∧ p.2 ≤ t + 1/2) at hp
    change (t ≤ p.2 ∧ p.2 ≤ t + 1/2) ∧ (0 ≤ 1-p.1 ∧ 1-p.1 ≤ 1)
    exact ⟨hp.2,⟨by linarith [hp.1.2],by linarith [hp.1.1]⟩⟩

private noncomputable def turnRectangle (r : Rectangle) : Rectangle :=
  ⟨r.width, r.height, quarterTurn r.start, r.rotation + ↑(Real.pi / 2)⟩

private theorem turn_motion (r : Rectangle) (p : ℝ × ℝ) :
    rigidMotion (turnRectangle r).start (turnRectangle r).rotation p =
      quarterTurn (rigidMotion r.start r.rotation p) := by
  apply Prod.ext <;>
    simp [rigidMotion, turnRectangle, quarterTurn, Real.Angle.cos_add_pi_div_two,
      Real.Angle.sin_add_pi_div_two] <;> ring

private theorem turn_toSet (r : Rectangle) :
    (turnRectangle r).toSet = quarterTurn '' r.toSet := by
  ext p
  constructor
  · rintro ⟨q,hq,hp⟩
    exact ⟨_,⟨q,hq,rfl⟩,(turn_motion r q).symm.trans hp⟩
  · rintro ⟨_,⟨q,hq,rfl⟩,hp⟩
    exact ⟨q,hq,(turn_motion r q).trans hp⟩

private noncomputable def turnConfiguration (c : Configuration) : Configuration where
  rect i := turnRectangle (c.rect i)
  rect_width := c.rect_width
  rect_height := c.rect_height

private theorem turn_packing (c : Configuration) (hc : c.IsPacking) :
    (turnConfiguration c).IsPacking := by
  intro i j hij
  change interior (turnRectangle (c.rect i)).toSet ∩
    interior (turnRectangle (c.rect j)).toSet = ∅
  rw [turn_toSet, turn_toSet, ← quarterTurn.image_interior, ← quarterTurn.image_interior,
    ← Set.image_inter quarterTurn.injective, hc hij, Set.image_empty]

private theorem turn_contained (c : Configuration) (hc : ∀ i, (c.rect i).toSet ⊆ unitSquare) :
    ∀ i, ((turnConfiguration c).rect i).toSet ⊆ unitSquare := by
  intro i
  change (turnRectangle (c.rect i)).toSet ⊆ _
  rw [turn_toSet]
  rintro _ ⟨p,hp,rfl⟩
  exact (quarterTurn_mem p).2 (hc i hp)

private theorem turn_cover (c : Configuration)
    (hc : ∀ p ∈ unitSquare, ∃ n, p ∈ (c.rect n).toSet) :
    ∀ p ∈ unitSquare, ∃ n, p ∈ ((turnConfiguration c).rect n).toSet := by
  intro p hp
  have hq : quarterTurn.symm p ∈ unitSquare :=
    (quarterTurn_mem _).1 (by simpa only [quarterTurn.apply_symm_apply] using hp)
  obtain ⟨n,hn⟩ := hc _ hq
  refine ⟨n,?_⟩
  change p ∈ (turnRectangle (c.rect n)).toSet
  rw [turn_toSet]
  exact ⟨_,hn,quarterTurn.apply_symm_apply p⟩

/-- Any contained packing can be put into horizontal-strip form. If the
original packing covered every point, the normalized one still does. -/
theorem horizontal_normal_form (c : Configuration) (hp : c.IsPacking)
    (hc : ∀ n, (c.rect n).toSet ⊆ unitSquare) :
    ∃ (d : Configuration) (t : ℝ), 0 ≤ t ∧ t ≤ 1/2 ∧
      (d.rect 0).toSet = Set.Icc 0 1 ×ˢ Set.Icc t (t + 1/2) ∧
      (∀ n, (d.rect n).toSet ⊆ unitSquare) ∧ d.IsPacking ∧
      ((∀ p ∈ unitSquare, ∃ n, p ∈ (c.rect n).toSet) →
        ∀ p ∈ unitSquare, ∃ n, p ∈ (d.rect n).toSet) := by
  obtain ⟨t,ht,ht',h|h⟩ := first_is_strip c (hc 0)
  · exact ⟨c,t,ht,ht',h,hc,hp,id⟩
  · refine ⟨turnConfiguration c,t,ht,ht',?_,turn_contained c hc,turn_packing c hp,turn_cover c⟩
    change (turnRectangle (c.rect 0)).toSet = _
    rw [turn_toSet,h,rotated_vertical]

#print axioms horizontal_normal_form

end OMA.ReciprocalRectangles
