import OMAReductions.R_wp_1_factorization_conjecture_R2

namespace OMA.CubicTriangle

open SimpleGraph

/-- A cubic graph on six vertices with a triangle is edge-colorable with three colors.
Each vertex in the triangle has one neighbor outside it. Each outside vertex has
an inside neighbor, so the cross edges form a perfect matching. Label the matched
pairs by elements of `Fin 3`, and color an edge by the sum of its endpoint labels. -/
theorem color_of_triangle (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hG : G.IsRegularOfDegree 3) (s : Finset (Fin 6)) (hs : s.card = 3)
    (hclique : ∀ {a b}, a ∈ s → b ∈ s → a ≠ b → G.Adj a b) :
    Nonempty (G.lineGraph.Coloring (Fin 3)) := by
  classical
  let t : Finset (Fin 6) := Finset.univ \ s
  have hm {a : Fin 6} : a ∈ t ↔ a ∉ s := by simp [t]
  have ht : t.card = 3 := by
    change (Finset.univ \ s).card = 3
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s)]
    simp [hs]
  have outside (a : Fin 6) (ha : a ∈ s) : ∃! b, b ∉ s ∧ G.Adj a b := by
    have hi : G.neighborFinset a ∩ s = s.erase a := by
      ext b
      simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_erase]
      exact ⟨fun ⟨hab, hb⟩ => ⟨hab.ne.symm, hb⟩,
        fun ⟨hne, hb⟩ => ⟨hclique ha hb hne.symm, hb⟩⟩
    have hc : (G.neighborFinset a \ s).card = 1 := by
      have h := Finset.card_sdiff_add_card_inter (G.neighborFinset a) s
      rw [hi, Finset.card_erase_of_mem ha, hs, card_neighborFinset_eq_degree, hG a] at h
      omega
    have hp : 0 < (G.neighborFinset a \ s).card := by rw [hc]; decide
    obtain ⟨b, hb⟩ := Finset.card_pos.1 hp
    have hb' := Finset.mem_sdiff.1 hb
    refine ⟨b, ⟨hb'.2, (G.mem_neighborFinset _ _).1 hb'.1⟩, ?_⟩
    intro c hc'
    exact Finset.card_le_one.1 hc.le c
      (Finset.mem_sdiff.2 ⟨(G.mem_neighborFinset _ _).2 hc'.2, hc'.1⟩) b hb
  have inside (b : Fin 6) (hb : b ∈ t) : ∃ a ∈ s, G.Adj b a := by
    by_contra h
    have hsub : G.neighborFinset b ⊆ t.erase b := by
      intro a ha
      have hba := (G.mem_neighborFinset _ _).1 ha
      exact Finset.mem_erase.2 ⟨hba.ne.symm, hm.2 fun has => h ⟨a, has, hba⟩⟩
    have hcard := Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree, hG b, Finset.card_erase_of_mem hb, ht] at hcard
    omega
  let f (a : s) : t :=
    ⟨(outside a.1 a.2).choose, hm.2 (outside a.1 a.2).choose_spec.1.1⟩
  have hf (a : s) : G.Adj a.1 (f a).1 := (outside a.1 a.2).choose_spec.1.2
  have hfeq {a b : Fin 6} (ha : a ∈ s) (hb : b ∉ s) (hab : G.Adj a b) :
      f ⟨a, ha⟩ = ⟨b, hm.2 hb⟩ := by
    exact Subtype.ext ((outside a ha).choose_spec.2 b ⟨hb, hab⟩).symm
  have hsurj : Function.Surjective f := by
    intro b
    obtain ⟨a, ha, hba⟩ := inside b.1 b.2
    exact ⟨⟨a, ha⟩, hfeq ha (hm.1 b.2) hba.symm⟩
  let es := s.equivFinOfCardEq hs
  let et := t.equivFinOfCardEq ht
  have hinj : Function.Injective f :=
    (Finite.injective_iff_surjective_of_equiv (es.trans et.symm)).2 hsurj
  let m : s ≃ t := Equiv.ofBijective f ⟨hinj, hsurj⟩
  let idx (v : Fin 6) : Fin 3 :=
    if hv : v ∈ s then es ⟨v, hv⟩ else es (m.symm ⟨v, hm.2 hv⟩)
  have mixed {a b : Fin 6} (ha : a ∈ s) (hb : b ∉ s) (he : idx a = idx b) : G.Adj a b := by
    have hpre : (⟨a, ha⟩ : s) = m.symm ⟨b, hm.2 hb⟩ :=
      es.injective (by simpa only [idx, dif_pos ha, dif_neg hb] using he)
    have hpost : m ⟨a, ha⟩ = ⟨b, hm.2 hb⟩ := by rw [hpre, m.apply_symm_apply]
    have hadj : G.Adj a (m ⟨a, ha⟩).1 := hf ⟨a, ha⟩
    simpa only [hpost] using hadj
  have mixedConflict {v y z : Fin 6} (hy : y ∈ s) (hz : z ∉ s)
      (hvy : G.Adj v y) (hvz : G.Adj v z) (he : idx y = idx z) : False := by
    have hyz := mixed hy hz he
    by_cases hv : v ∈ s
    · have eq : (⟨v, hv⟩ : s) = ⟨y, hy⟩ :=
        hinj ((hfeq hv hz hvz).trans (hfeq hy hz hyz).symm)
      exact hvy.ne (congrArg Subtype.val eq)
    · have eq := ((outside y hy).choose_spec.2 v ⟨hv, hvy.symm⟩).trans
        ((outside y hy).choose_spec.2 z ⟨hz, hyz⟩).symm
      exact hvz.ne eq
  let color (v w : Fin 6) : Fin 3 := idx v + idx w
  refine OMA.R_wp_1_factorization_conjecture_R2.coloring_of_pair G color
    (fun v w => add_comm (idx v) (idx w)) ?_
  intro v y z hvy hvz he
  have he' : idx y = idx z := add_left_cancel (show idx v + idx y = idx v + idx z from he)
  by_cases hy : y ∈ s <;> by_cases hz : z ∈ s
  · exact congrArg Subtype.val (es.injective (by simpa only [idx, dif_pos hy, dif_pos hz] using he'))
  · exact (mixedConflict hy hz hvy hvz he').elim
  · exact (mixedConflict hz hy hvz hvy he'.symm).elim
  · have eq : (⟨y, hm.2 hy⟩ : t) = ⟨z, hm.2 hz⟩ :=
      m.symm.injective (es.injective (by simpa only [idx, dif_neg hy, dif_neg hz] using he'))
    exact congrArg Subtype.val eq

/-- The six-vertex base case of the odd threshold branch. In the absence of
triangles, the two neighborhoods of an edge partition the vertex set into
independent triples. The same modular-sum scheme colors the edges. -/
theorem color_cubic (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hG : G.IsRegularOfDegree 3) : Nonempty (G.lineGraph.Coloring (Fin 3)) := by
  classical
  by_cases h : ∃ s : Finset (Fin 6), s.card = 3 ∧
      ∀ ⦃v w⦄, v ∈ s → w ∈ s → v ≠ w → G.Adj v w
  · obtain ⟨s, hs, hc⟩ := h
    exact color_of_triangle G hG s hs (fun {v w} hv hw hne => @hc v w hv hw hne)
  have noTri {a b c : Fin 6} (hab : G.Adj a b) (hac : G.Adj a c)
      (hbc : G.Adj b c) : False := by
    apply h
    refine ⟨{a, b, c}, Finset.card_eq_three.2 ⟨a, b, c, hab.ne, hac.ne, hbc.ne, rfl⟩, ?_⟩
    intro v w hv hw hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
    rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | assumption | exact Adj.symm (by assumption)
  let a : Fin 6 := 0
  let S := G.neighborFinset a
  have hs : S.card = 3 := (G.card_neighborFinset_eq_degree a).trans (hG a)
  have hpos : 0 < S.card := by rw [hs]; decide
  obtain ⟨b, hb⟩ := Finset.card_pos.1 hpos
  have hab := (G.mem_neighborFinset a b).1 hb
  let T := G.neighborFinset b
  have ht : T.card = 3 := (G.card_neighborFinset_eq_degree b).trans (hG b)
  have hd : Disjoint S T := Finset.disjoint_left.2 fun x hx hy =>
    noTri hab ((G.mem_neighborFinset a x).1 hx) ((G.mem_neighborFinset b x).1 hy)
  have cover : S ∪ T = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hd, hs, ht, Fintype.card_fin]
  have tm {v : Fin 6} (hv : v ∉ S) : v ∈ T :=
    (Finset.mem_union.1 (by rw [cover]; exact Finset.mem_univ v)).resolve_left hv
  have indS {v w : Fin 6} (hv : v ∈ S) (hw : w ∈ S) (ha : G.Adj v w) : False :=
    noTri ((G.mem_neighborFinset a v).1 hv) ((G.mem_neighborFinset a w).1 hw) ha
  have indT {v w : Fin 6} (hv : v ∈ T) (hw : w ∈ T) (ha : G.Adj v w) : False :=
    noTri ((G.mem_neighborFinset b v).1 hv) ((G.mem_neighborFinset b w).1 hw) ha
  let es := S.equivFinOfCardEq hs
  let et := T.equivFinOfCardEq ht
  let idx (v : Fin 6) : Fin 3 := if hv : v ∈ S then es ⟨v, hv⟩ else et ⟨v, tm hv⟩
  let color (v w : Fin 6) : Fin 3 := idx v + idx w
  refine OMA.R_wp_1_factorization_conjecture_R2.coloring_of_pair G color
    (fun v w => add_comm (idx v) (idx w)) ?_
  intro v y z hy hz he
  have he' : idx y = idx z := add_left_cancel (show idx v + idx y = idx v + idx z from he)
  by_cases hv : v ∈ S
  · have hny : y ∉ S := fun hm => indS hv hm hy
    have hnz : z ∉ S := fun hm => indS hv hm hz
    exact congrArg Subtype.val (et.injective (by simpa only [idx, dif_neg hny, dif_neg hnz] using he'))
  · have hmy : y ∈ S := by by_contra hm; exact indT (tm hv) (tm hm) hy
    have hmz : z ∈ S := by by_contra hm; exact indT (tm hv) (tm hm) hz
    exact congrArg Subtype.val (es.injective (by simpa only [idx, dif_pos hmy, dif_pos hmz] using he'))

end OMA.CubicTriangle

#print axioms OMA.CubicTriangle.color_of_triangle
#print axioms OMA.CubicTriangle.color_cubic
