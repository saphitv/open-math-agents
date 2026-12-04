import Mathlib

namespace Unavoidable

open SimpleGraph

abbrev Graph (k : ℕ) := SimpleGraph (Fin k)

def Hits {k : ℕ} (n : ℕ) (F : Finset (Graph k)) : Prop :=
  ∀ G : Graph n, ∃ H ∈ F, Nonempty (H ↪g G)

noncomputable def coverNumber (k n : ℕ) : ℕ :=
  sInf {m | ∃ F : Finset (Graph k), F.card = m ∧ Hits n F}

lemma upper {k n : ℕ} {F : Finset (Graph k)} (h : Hits n F) :
    coverNumber k n ≤ F.card := Nat.sInf_le ⟨F, rfl, h⟩

lemma attains {k n : ℕ} (h : k ≤ n) :
    ∃ F : Finset (Graph k), F.card = coverNumber k n ∧ Hits n F := by
  classical
  refine Nat.sInf_mem (s := {m | ∃ F : Finset (Graph k), F.card = m ∧ Hits n F}) ?_
  refine ⟨Fintype.card (Graph k), Finset.univ, Finset.card_univ, fun G => ?_⟩
  let f : Fin k ↪ Fin n := Fin.castLEEmb h
  exact ⟨G.comap f, Finset.mem_univ _, ⟨SimpleGraph.Embedding.comap f G⟩⟩

lemma both {k n : ℕ} {F : Finset (Graph k)} (h : Hits n F) :
    (⊥ : Graph k) ∈ F ∧ (⊤ : Graph k) ∈ F := by
  constructor
  · obtain ⟨H, hF, ⟨f⟩⟩ := h ⊥
    have eq : H = ⊥ := by
      ext x y
      exact f.map_rel_iff.symm
    simpa only [eq] using hF
  · obtain ⟨H, hF, ⟨f⟩⟩ := h ⊤
    have eq : H = ⊤ := by
      ext x y
      exact f.map_rel_iff.symm.trans (by simp only [top_adj, f.injective.ne_iff])
    simpa only [eq] using hF

noncomputable def homogeneous (k : ℕ) : Finset (Graph k) := by
  classical
  exact {⊥, ⊤}

lemma homogeneous_card {k : ℕ} (hk : 2 ≤ k) : (homogeneous k).card = 2 := by
  classical
  have hn : (⊥ : Graph k) ≠ ⊤ := by
    intro h
    let x : Fin k := ⟨0, by omega⟩
    let y : Fin k := ⟨1, by omega⟩
    have hxy : x ≠ y := by intro e; have := congrArg Fin.val e; simp [x, y] at this
    have : (⊥ : Graph k).Adj x y := by
      rw [h, top_adj]
      exact hxy
    exact this
  simp [homogeneous, hn]

/-- Two types suffice exactly when every graph has a homogeneous induced k-set. -/
theorem two_iff {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
    coverNumber k n = 2 ↔ Hits n (homogeneous k) := by
  classical
  obtain ⟨F, hcard, hF⟩ := attains hn
  have hboth := both hF
  have hsub : homogeneous k ⊆ F := by
    simpa only [homogeneous, Finset.insert_subset_iff, Finset.singleton_subset_iff] using hboth
  have htwo : (homogeneous k).card = 2 := homogeneous_card hk
  constructor
  · intro h
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    rwa [heq]
  · intro h
    have hl := Finset.card_le_card hsub
    have hu := upper h
    omega

theorem mono {k n n' : ℕ} (hk : k ≤ n) (hn : n ≤ n') :
    coverNumber k n' ≤ coverNumber k n := by
  obtain ⟨F, hcard, hF⟩ := attains hk
  rw [← hcard]
  apply upper
  intro G
  let f : Fin n ↪ Fin n' := Fin.castLEEmb hn
  obtain ⟨H, hH, ⟨e⟩⟩ := hF (G.comap f)
  exact ⟨H, hH, ⟨e.trans (SimpleGraph.Embedding.comap f G)⟩⟩

private lemma degree_le_two {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    (h : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 3) (v : Fin n) : G.degree v ≤ 2 := by
  by_contra! hd
  obtain ⟨S, hS, hcS⟩ := Finset.exists_subset_card_eq (s := G.neighborFinset v) (n := 3) hd
  apply hc S
  refine ⟨?_, hcS⟩
  intro a ha b hb hab
  refine ⟨hab, fun e => ?_⟩
  exact h {v, a, b} (is3Clique_triple_iff.mpr
    ⟨(by simpa only [mem_neighborFinset] using hS ha), (by simpa only [mem_neighborFinset] using hS hb), e⟩)

private lemma no_homogeneous_degrees {n : ℕ} (G : Graph n) [DecidableRel G.Adj]
    (h : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 3) (v : Fin n) :
    G.degree v ≤ 2 ∧ n - 1 - G.degree v ≤ 2 := by
  refine ⟨degree_le_two G h hc v, ?_⟩
  have hv := degree_le_two Gᶜ hc (by simpa using h) v
  simpa only [degree_compl, Fintype.card_fin] using hv

/-- Ramsey's bound on six vertices, expressed as a two-element hitting family. -/
lemma homogeneous_six {n : ℕ} (hn : 6 ≤ n) : Hits n (homogeneous 3) := by
  classical
  intro G
  by_cases h : G.CliqueFree 3
  · by_cases hc : Gᶜ.CliqueFree 3
    · have h0 := no_homogeneous_degrees G h hc (⟨0, by omega⟩ : Fin n)
      omega
    · have f := Embedding.complEquiv (topEmbeddingOfNotCliqueFree hc)
      exact ⟨⊥, by simp [homogeneous], ⟨by simpa using f⟩⟩
  · exact ⟨⊤, by simp [homogeneous], ⟨topEmbeddingOfNotCliqueFree h⟩⟩

private noncomputable def family : Finset (Graph 3) := by
  classical
  exact insert (edge 0 1) (homogeneous 3)

private lemma one_edge {n : ℕ} (G : Graph n) {u v w : Fin n} (huv : G.Adj u v)
    (huw : ¬G.Adj u w) (hvw : ¬G.Adj v w) (hwu : w ≠ u) (hwv : w ≠ v) :
    Nonempty (edge (0 : Fin 3) 1 ↪g G) := by
  let f : Fin 3 → Fin n := ![u, v, w]
  have hu' : ¬G.Adj w u := fun h => huw h.symm
  have hv' : ¬G.Adj w v := fun h => hvw h.symm
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, huv.ne, huv.ne.symm, hwu.symm, hwv.symm]
  · intro i j
    change G.Adj (f i) (f j) ↔ (edge (0 : Fin 3) 1).Adj i j
    fin_cases i <;> fin_cases j <;> simp [f, edge_adj, huv, huv.symm, huw, hvw, hu', hv']

private lemma family_hits_five : Hits 5 family := by
  classical
  intro G
  by_cases h : G.CliqueFree 3
  · by_cases hc : Gᶜ.CliqueFree 3
    · have hdeg (v : Fin 5) : G.degree v = 2 := by
        have hv := no_homogeneous_degrees G h hc v
        omega
      let u : Fin 5 := 0
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset u).card by simp [hdeg])
      have huv : G.Adj u v := by simpa only [mem_neighborFinset] using hv
      have hcard : (G.neighborFinset u ∪ G.neighborFinset v).card <
          (Finset.univ : Finset (Fin 5)).card := by
        have hb := Finset.card_union_le (G.neighborFinset u) (G.neighborFinset v)
        simp [hdeg] at hb ⊢
        omega
      obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      have hww := Finset.notMem_union.mp hw
      refine ⟨edge 0 1, by simp [family], ?_⟩
      apply one_edge G huv (fun h => hww.1 (by simpa only [mem_neighborFinset] using h))
        (fun h => hww.2 (by simpa only [mem_neighborFinset] using h))
      · rintro rfl
        exact hww.2 (by simpa only [mem_neighborFinset] using huv.symm)
      · rintro rfl
        exact hww.1 hv
    · have f := Embedding.complEquiv (topEmbeddingOfNotCliqueFree hc)
      exact ⟨⊥, by simp [family, homogeneous], ⟨by simpa using f⟩⟩
  · exact ⟨⊤, by simp [family, homogeneous], ⟨topEmbeddingOfNotCliqueFree h⟩⟩

private lemma cycle_no_homogeneous : ¬ Hits 5 (homogeneous 3) := by
  classical
  intro h
  have hf : (cycleGraph 5).CliqueFree 3 := by unfold CliqueFree; decide
  have hfc : (cycleGraph 5)ᶜ.CliqueFree 3 := by unfold CliqueFree; decide
  obtain ⟨H, hH, ⟨f⟩⟩ := h (cycleGraph 5)
  simp only [homogeneous, Finset.mem_insert, Finset.mem_singleton] at hH
  rcases hH with rfl | rfl
  · have e : (⊤ : Graph 3) ↪g (cycleGraph 5)ᶜ := by simpa using Embedding.complEquiv f
    exact e.isContained.not_cliqueFree hfc
  · exact f.isContained.not_cliqueFree hf

theorem at_five : coverNumber 3 5 = 3 := by
  classical
  have hcard : family.card ≤ 3 := by
    unfold family
    exact (Finset.card_insert_le _ _).trans (by rw [homogeneous_card (by decide : 2 ≤ 3)])
  obtain ⟨F, hF, hhit⟩ := attains (by decide : 3 ≤ 5)
  have hlo := Finset.card_le_card (show homogeneous 3 ⊆ F by
    simpa only [homogeneous, Finset.insert_subset_iff, Finset.singleton_subset_iff] using both hhit)
  rw [homogeneous_card (by decide : 2 ≤ 3), hF] at hlo
  have hhi := (upper family_hits_five).trans hcard
  have hnot := mt (two_iff (by decide : 2 ≤ 3) (by decide : 3 ≤ 5)).mp cycle_no_homogeneous
  omega

theorem at_six_or_more {n : ℕ} (hn : 6 ≤ n) : coverNumber 3 n = 2 :=
  (two_iff (by decide) (by omega)).mpr (homogeneous_six hn)

private noncomputable def fourFamily : Finset (Graph 3) := by
  classical
  exact insert (edge 0 1) (insert (edge 0 1)ᶜ (homogeneous 3))

private lemma four_hits_three : Hits 3 fourFamily := by
  classical
  intro G
  have single (u v w : Fin 3) (huv : G.Adj u v) (huw : ¬G.Adj u w) (hvw : ¬G.Adj v w)
      (hwu : w ≠ u) (hwv : w ≠ v) : ∃ H ∈ fourFamily, Nonempty (H ↪g G) :=
    ⟨edge 0 1, by simp [fourFamily], one_edge G huv huw hvw hwu hwv⟩
  have double (u v w : Fin 3) (huv : ¬G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w)
      (hvu : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v) : ∃ H ∈ fourFamily, Nonempty (H ↪g G) := by
    obtain ⟨f⟩ := one_edge Gᶜ ⟨hvu, huv⟩ (fun h => h.2 huw) (fun h => h.2 hvw) hwu hwv
    refine ⟨(edge 0 1)ᶜ, by simp [fourFamily], ⟨?_⟩⟩
    simpa only [compl_compl] using Embedding.complEquiv f
  by_cases h01 : G.Adj 0 1 <;> by_cases h02 : G.Adj 0 2 <;> by_cases h12 : G.Adj 1 2
  · exact ⟨⊤, by simp [fourFamily, homogeneous], ⟨topEmbeddingOfNotCliqueFree
      (fun h => h _ (is3Clique_triple_iff.mpr ⟨h01, h02, h12⟩))⟩⟩
  · exact double 1 2 0 h12 h01.symm h02.symm (by decide) (by decide) (by decide)
  · exact double 0 2 1 h02 h01 h12.symm (by decide) (by decide) (by decide)
  · exact single 0 1 2 h01 h02 h12 (by decide) (by decide)
  · exact double 0 1 2 h01 h02 h12 (by decide) (by decide) (by decide)
  · exact single 0 2 1 h02 h01 (fun h => h12 h.symm) (by decide) (by decide)
  · exact single 1 2 0 h12 (fun h => h01 h.symm) (fun h => h02 h.symm) (by decide) (by decide)
  · have h : ¬Gᶜ.CliqueFree 3 := fun hf => hf _ (is3Clique_triple_iff.mpr
      ⟨⟨by decide, h01⟩, ⟨by decide, h02⟩, ⟨by decide, h12⟩⟩)
    exact ⟨⊥, by simp [fourFamily, homogeneous], ⟨by
      simpa using Embedding.complEquiv (topEmbeddingOfNotCliqueFree h)⟩⟩

private def tripleEdges {n : ℕ} (G : Graph n) [DecidableRel G.Adj] (a b c : Fin n) : ℕ :=
  (if G.Adj a b then 1 else 0) + (if G.Adj a c then 1 else 0) + (if G.Adj b c then 1 else 0)

private noncomputable def count3 (H : Graph 3) : ℕ := by
  classical
  exact tripleEdges H 0 1 2

private lemma count3_of_embedding {n : ℕ} {H : Graph 3} {G : Graph n} [DecidableRel G.Adj]
    (f : H ↪g G) : count3 H = tripleEdges G (f 0) (f 1) (f 2) := by
  classical
  unfold count3 tripleEdges
  have h01 := f.map_adj_iff (v := 0) (w := 1)
  have h02 := f.map_adj_iff (v := 0) (w := 2)
  have h12 := f.map_adj_iff (v := 1) (w := 2)
  have same {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
      (if P then (1 : ℕ) else 0) = (if Q then 1 else 0) := by
    by_cases hp : P
    · rw [if_pos hp, if_pos (h.mp hp)]
    · rw [if_neg hp, if_neg (fun hq => hp (h.mpr hq))]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (same h01.symm) (same h02.symm)) (same h12.symm)

private def matching : Graph 4 where
  Adj a b := a ≠ b ∧ a.val / 2 = b.val / 2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance : DecidableRel matching.Adj :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ a.val / 2 = b.val / 2))

private lemma matching_triples : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
    tripleEdges matching a b c = 1 := by decide

private lemma antimatched_triples : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
    tripleEdges matchingᶜ a b c = 2 := by decide

private lemma at_four_lower : 4 ≤ coverNumber 3 4 := by
  classical
  obtain ⟨F, hF, hhit⟩ := attains (by decide : 3 ≤ 4)
  obtain ⟨H, hH, ⟨f⟩⟩ := hhit matching
  obtain ⟨J, hJ, ⟨g⟩⟩ := hhit matchingᶜ
  have h1 : count3 H = 1 := (count3_of_embedding f).trans (matching_triples _ _ _
    (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide)))
  have h2 : count3 J = 2 := (count3_of_embedding g).trans (antimatched_triples _ _ _
    (g.injective.ne (by decide)) (g.injective.ne (by decide)) (g.injective.ne (by decide)))
  have h0 : count3 (⊥ : Graph 3) = 0 := by simp [count3, tripleEdges]
  have h3 : count3 (⊤ : Graph 3) = 3 := by simp [count3, tripleEdges]
  have hb := both hhit
  have allCounts : ({0, 1, 2, 3} : Finset ℕ) ⊆ F.image count3 := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨Finset.mem_image.mpr ⟨⊥, hb.1, h0⟩, Finset.mem_image.mpr ⟨H, hH, h1⟩,
      Finset.mem_image.mpr ⟨J, hJ, h2⟩, Finset.mem_image.mpr ⟨⊤, hb.2, h3⟩⟩
  rw [← hF]
  exact (by decide : ({0, 1, 2, 3} : Finset ℕ).card = 4) ▸
    (Finset.card_le_card allCounts).trans Finset.card_image_le

private lemma at_three_upper : coverNumber 3 3 ≤ 4 := by
  classical
  refine (upper four_hits_three).trans ?_
  unfold fourFamily
  have a := Finset.card_insert_le (edge (0 : Fin 3) 1) (insert (edge 0 1)ᶜ (homogeneous 3))
  have b := Finset.card_insert_le ((edge (0 : Fin 3) 1)ᶜ) (homogeneous 3)
  rw [homogeneous_card (by decide : 2 ≤ 3)] at b
  omega

theorem at_three : coverNumber 3 3 = 4 :=
  le_antisymm at_three_upper (at_four_lower.trans (mono (by decide) (by decide)))

theorem at_four : coverNumber 3 4 = 4 :=
  le_antisymm ((mono (by decide) (by decide)).trans at_three_upper) at_four_lower

#print axioms two_iff
#print axioms mono
#print axioms at_three
#print axioms at_four
#print axioms at_five
#print axioms at_six_or_more

end Unavoidable
