import OMAReductions.R_Erdos719_erdos_719_R1

/-! Covers for intersecting simplex families and their decomposition consequences. -/

open Finset
namespace Simplex719
variable {V : Type*} [DecidableEq V]
abbrev Hits (r : ℕ) (F C : Finset (Finset V)) :=
  ∀ S ∈ F, ∃ e ∈ C, e ∈ S.powersetCard r
abbrev Overlap (r : ℕ) (F : Finset (Finset V)) :=
  ∀ A ∈ F, ∀ B ∈ F, r ≤ (A ∩ B).card

lemma pair_cover (r : ℕ) (F : Finset (Finset V)) (h : Overlap r F) :
    ∃ C, Hits r F C ∧ 2*C.card ≤ F.card + 1 := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl | ⟨A,hA⟩
    · exact ⟨∅, by simp [Hits], by simp⟩
    rcases (F.erase A).eq_empty_or_nonempty with hsingle | ⟨B,hB⟩
    · obtain ⟨e, hes, hec⟩ := exists_subset_card_eq (h A hA A hA)
      refine ⟨{e}, ?_, ?_⟩
      · intro S hS
        have hSA : S = A := by
          by_contra hh
          have := mem_erase.mpr ⟨hh,hS⟩
          rw [hsingle] at this
          simp at this
        subst S
        exact ⟨e, mem_singleton_self _, mem_powersetCard.mpr ⟨hes.trans inter_subset_left,hec⟩⟩
      · have := card_pos.mpr (show F.Nonempty from ⟨A,hA⟩)
        simp only [card_singleton]; omega
    · let R := (F.erase A).erase B
      have hR : R ⊆ F := (erase_subset ..).trans (erase_subset ..)
      have hc : R.card + 2 = F.card := by
        dsimp [R]
        rw [card_erase_of_mem hB, card_erase_of_mem hA]
        have := card_pos.mpr (show (F.erase A).Nonempty from ⟨B,hB⟩)
        rw [card_erase_of_mem hA] at this
        omega
      obtain ⟨C,hC,hsize⟩ := ih R (Finset.ssubset_iff_subset_ne.mpr ⟨hR, fun eq => by rw [eq] at hc; omega⟩)
        (fun S hS T hT => h S (hR hS) T (hR hT))
      obtain ⟨e, hes, hec⟩ := exists_subset_card_eq (h A hA B (mem_erase.mp hB).2)
      refine ⟨insert e C, ?_, ?_⟩
      · intro S hS
        by_cases hSA : S=A
        · subst S; exact ⟨e, mem_insert_self .., mem_powersetCard.mpr ⟨hes.trans inter_subset_left, hec⟩⟩
        by_cases hSB : S=B
        · subst S; exact ⟨e, mem_insert_self .., mem_powersetCard.mpr ⟨hes.trans inter_subset_right, hec⟩⟩
        obtain ⟨f,hf,hfS⟩ := hC S (mem_erase.mpr ⟨hSB,mem_erase.mpr ⟨hSA,hS⟩⟩)
        exact ⟨f,mem_insert_of_mem hf,hfS⟩
      · have := card_insert_le e C
        omega

lemma star_or_small (r : ℕ) (F : Finset (Finset V)) (hu : F.IsUniform (r+1))
    (ho : Overlap r F) :
    (∃ e, e.card = r ∧ ∀ S ∈ F, e ⊆ S) ∨ F.card ≤ r+2 := by
  classical
  by_cases hs : F.card ≤ 1
  · exact Or.inr (by omega)
  obtain ⟨A, hA, B, hB, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
  have ha := hu A hA
  have hb := hu B hB
  let I := A ∩ B
  let U := A ∪ B
  have hi : I.card = r := by
    have hlow := ho A hA B hB
    have hle := card_le_card (inter_subset_left (s₁ := A) (s₂ := B))
    change (A ∩ B).card = r
    by_contra! h
    have hIA := eq_of_subset_of_card_le (inter_subset_left (s₁ := A) (s₂ := B)) (by omega)
    have hIB := eq_of_subset_of_card_le (inter_subset_right (s₁ := A) (s₂ := B)) (by omega)
    exact hne (hIA.symm.trans hIB)
  have hU : U.card = r+2 := by
    have ht := card_union_add_card_inter A B
    change (A ∩ B).card = r at hi
    change (A ∪ B).card = r+2
    omega
  have erase_eq (S : Finset V) (hS : S ∈ F) (x : V) (hx : x ∈ S) (hxU : x ∉ U) :
      S.erase x = I := by
    have hSx : (S.erase x).card = r := by rw [card_erase_of_mem hx, hu S hS]; omega
    have sub (Q : Finset V) (hQ : Q ∈ F) (hQU : Q ⊆ U) : S.erase x ⊆ Q := by
      have hsub : S ∩ Q ⊆ S.erase x := by
        intro y hy
        exact mem_erase.mpr ⟨fun he => hxU (he ▸ hQU (mem_inter.mp hy).2), (mem_inter.mp hy).1⟩
      have heq := eq_of_subset_of_card_le hsub (hSx ▸ ho S hS Q hQ)
      exact heq ▸ inter_subset_right
    exact eq_of_subset_of_card_le
      (subset_inter (sub A hA subset_union_left) (sub B hB subset_union_right)) (by omega)
  by_cases htop : ∀ S ∈ F, S ⊆ U
  · right
    have incl : F ⊆ U.powersetCard (r+1) :=
      fun S hS => mem_powersetCard.mpr ⟨htop S hS, hu S hS⟩
    simpa [card_powersetCard, hU, Nat.choose_succ_self_right] using card_le_card incl
  · push Not at htop
    obtain ⟨S,hS,hout⟩ := htop
    obtain ⟨x,hx,hxU⟩ := not_subset.mp hout
    have he := erase_eq S hS x hx hxU
    refine Or.inl ⟨I, hi, fun Q hQ => ?_⟩
    by_cases hQtop : Q ⊆ U
    · have hsub : S ∩ Q ⊆ S.erase x := by
        intro y hy
        exact mem_erase.mpr ⟨fun h => hxU (h ▸ hQtop (mem_inter.mp hy).2), (mem_inter.mp hy).1⟩
      have heq := eq_of_subset_of_card_le hsub (by rw [he,hi]; exact ho S hS Q hQ)
      rw [← he, ← heq]
      exact inter_subset_right
    · obtain ⟨y,hy,hyU⟩ := not_subset.mp hQtop
      rw [← erase_eq Q hQ y hy hyU]
      exact erase_subset ..

lemma class_cover {r : ℕ} (F : Finset (Finset V)) (hu : F.IsUniform (r+1))
    (ho : Overlap r F) : ∃ C, Hits r F C ∧ 2*C.card ≤ r+3 := by
  rcases star_or_small r F hu ho with ⟨e, he, hs⟩ | hsmall
  · exact ⟨{e}, fun S hS => ⟨e, mem_singleton_self _, mem_powersetCard.mpr ⟨hs S hS, he⟩⟩, by simp⟩
  · obtain ⟨C, hC, hsize⟩ := pair_cover r F ho
    exact ⟨C, hC, by omega⟩

abbrev Simplex (H : Finset (Finset V)) (r : ℕ) (S : Finset V) :=
  S.card = r+1 ∧ S.powersetCard r ⊆ H
abbrev Packing (H : Finset (Finset V)) (r : ℕ) (P : Finset (Finset V)) :=
  (∀ S ∈ P, Simplex H r S) ∧ (P : Set (Finset V)).PairwiseDisjoint (fun S => S.powersetCard r)

lemma packing_decomposition (H : Finset (Finset V)) (r : ℕ) (hu : H.IsUniform r)
    (P : Finset (Finset V)) (hP : Packing H r P) :
    ∃ D, H.IsCompleteHypergraphDecomposition r D ∧ D.card + r*P.card ≤ H.card := by
  classical
  let Z := P.biUnion (fun S => S.powersetCard r)
  let L := H \ Z
  have hZH : Z ⊆ H := by
    intro e he
    obtain ⟨S,hS,heS⟩ := mem_biUnion.mp he
    exact (hP.1 S hS).2 heS
  have hcZ : Z.card = P.card * (r+1) := by
    rw [show Z = _ from rfl, card_biUnion hP.2]
    apply sum_const_nat
    intro S hS
    rw [card_powersetCard, (hP.1 S hS).1, Nat.choose_succ_self_right]
  have hsingle (S : Finset V) (hS : S ∈ L) : S.powersetCard r = {S} := by
    rw [← hu S (mem_sdiff.mp hS).1, powersetCard_self]
  have hcost := card_sdiff_add_card_eq_card hZH
  change L.card + Z.card = H.card at hcost
  have hcross (S T : Finset V) (hS : S ∈ P) (hT : T ∈ L) :
      Disjoint (S.powersetCard r) (T.powersetCard r) := by
    rw [hsingle T hT, disjoint_singleton_right]
    exact fun ht => (mem_sdiff.mp hT).2 (mem_biUnion.mpr ⟨S,hS,ht⟩)
  refine ⟨P ∪ L, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro S hS
    rcases mem_union.mp hS with h | h
    · exact Or.inr (hP.1 S h).1
    · exact Or.inl (hu S (mem_sdiff.mp h).1)
  · ext e
    constructor
    · intro he
      by_cases hh : e ∈ Z
      · obtain ⟨S,hS,hm⟩ := mem_biUnion.mp hh
        exact mem_biUnion.mpr ⟨S,mem_union_left _ hS,hm⟩
      · have hl : e ∈ L := mem_sdiff.mpr ⟨he,hh⟩
        exact mem_biUnion.mpr ⟨e,mem_union_right _ hl,by rw [hsingle e hl]; exact mem_singleton_self _⟩
    · intro he
      obtain ⟨S,hS,hm⟩ := mem_biUnion.mp he
      rcases mem_union.mp hS with h | h
      · exact (hP.1 S h).2 hm
      · rw [hsingle S h, mem_singleton] at hm
        exact hm ▸ (mem_sdiff.mp h).1
  · intro S hS T hT hne
    rcases mem_union.mp hS with h | h <;> rcases mem_union.mp hT with g | g
    · exact hP.2 h g hne
    · exact hcross S T h g
    · exact (hcross T S g h).symm
    · simpa [hsingle S h, hsingle T g] using hne
  · have := card_union_le P L
    rw [hcZ, Nat.mul_succ, Nat.mul_comm P.card r] at hcost
    omega

lemma of_cover_and_packing {n r : ℕ} (H : Finset (Finset (Fin n))) (hu : H.IsUniform r)
    (P C : Finset (Finset (Fin n))) (hp : Packing H r P)
    (hit : ∀ S, Simplex H r S → ∃ e ∈ C, e ∈ S.powersetCard r)
    (budget : C.card ≤ r*P.card) :
    ∃ D, H.IsCompleteHypergraphDecomposition r D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n r (r+1) := by
  classical
  have free : ¬ (H \ C).ContainsCompleteHypergraph r (r+1) := by
    rintro ⟨S,hS,hin⟩
    obtain ⟨e,he,hes⟩ := hit S ⟨hS, hin.trans sdiff_subset⟩
    exact (mem_sdiff.mp (hin hes)).2 he
  have hext : (H \ C).card ≤ Hypergraph.cliqueExtremalNumber n r (r+1) := by
    unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
    apply le_sup (f := Finset.card)
    simp only [mem_filter, mem_powerset]
    refine ⟨fun e he => ?_, free⟩
    exact mem_powersetCard.mpr ⟨subset_univ _,hu e (mem_sdiff.mp he).1⟩
  obtain ⟨D,hD,hsize⟩ := packing_decomposition H r hu P hp
  have hleft := card_le_card_sdiff_add_card (s := H) (t := C)
  exact ⟨D,hD,by omega⟩

lemma clustered {n r k : ℕ} (H : Finset (Finset (Fin n))) (hu : H.IsUniform r)
    (P : Finset (Finset (Fin n))) (hp : Packing H r P)
    (F : Fin k → Finset (Finset (Fin n))) (hc : ∀ S, Simplex H r S → ∃ i, S ∈ F i)
    (hf : ∀ i, (F i).IsUniform (r+1)) (ho : ∀ i, Overlap r (F i))
    (budget : k * ((r+3)/2) ≤ r * P.card) :
    ∃ D, H.IsCompleteHypergraphDecomposition r D ∧ D.card ≤ Hypergraph.cliqueExtremalNumber n r (r+1) := by
  classical
  choose C hC hsize using fun i => class_cover (F i) (hf i) (ho i)
  apply of_cover_and_packing H hu P (univ.biUnion C) hp
  · intro S hS
    obtain ⟨i,hi⟩ := hc S hS
    obtain ⟨e,he,hes⟩ := hC i S hi
    exact ⟨e,mem_biUnion.mpr ⟨i,mem_univ _,he⟩,hes⟩
  · calc
      _ ≤ ∑ i : Fin k, (C i).card := card_biUnion_le
      _ ≤ ∑ _i : Fin k, ((r+3)/2) := sum_le_sum fun i _ => by have := hsize i; omega
      _ = k * ((r+3)/2) := by simp
      _ ≤ _ := budget

abbrev Transversal (H : Finset (Finset V)) (r : ℕ) (C : Finset (Finset V)) :=
  ∀ S, Simplex H r S → ∃ e ∈ C, e ∈ S.powersetCard r

lemma pack_or_hit {n r : ℕ} (k : ℕ) (H : Finset (Finset (Fin n)))
    (hnon : ∃ S, Simplex H r S) :
    ∃ P, Packing H r P ∧ (k ≤ P.card ∨ ∃ C, Transversal H r C ∧
      C.card + (r+1) ≤ (r+1)*P.card + (r+3)/2) := by
  classical
  induction k generalizing H with
  | zero => exact ⟨∅, by simp [Packing], Or.inl (Nat.zero_le _)⟩
  | succ k ih =>
    let F : Finset (Finset (Fin n)) := univ.filter (Simplex H r)
    have memF (S) : S ∈ F ↔ Simplex H r S := by simp [F]
    by_cases ho : Overlap r F
    · obtain ⟨C, hC, hc⟩ := class_cover F (fun S hS => ((memF S).mp hS).1) ho
      obtain ⟨S, hS⟩ := hnon
      refine ⟨{S}, ⟨by simpa using hS, by simp⟩, Or.inr ⟨C,fun T hT => hC T ((memF T).2 hT), ?_⟩⟩
      simp only [card_singleton, Nat.mul_one]; omega
    · unfold Overlap at ho
      push Not at ho
      obtain ⟨A, hAF, B, hBF, hinter⟩ := ho
      have hA := (memF A).mp hAF
      have hB := (memF B).mp hBF
      let E := A.powersetCard r
      let G := H \ E
      have dis : Disjoint E (B.powersetCard r) := by
        apply Finset.disjoint_left.mpr
        intro e he hf
        have hs := subset_inter (mem_powersetCard.mp he).1 (mem_powersetCard.mp hf).1
        have hc := (mem_powersetCard.mp he).2
        have := card_le_card hs
        omega
      have hBG : Simplex G r B :=
        ⟨hB.1,fun e he => mem_sdiff.mpr ⟨hB.2 he,fun hh => disjoint_left.mp dis hh he⟩⟩
      obtain ⟨P,hP,hres⟩ := ih G ⟨B,hBG⟩
      have hsize : E.card = r+1 := by simp [E,card_powersetCard,hA.1]
      have separate (S) (hS : S ∈ P) : Disjoint E (S.powersetCard r) :=
        disjoint_left.mpr (fun e he hs => (mem_sdiff.mp ((hP.1 S hS).2 hs)).2 he)
      have hnot : A ∉ P := by
        intro hh
        have d := separate A hh
        change Disjoint E E at d
        have hz : E = ∅ := disjoint_self.mp d
        simp [hz] at hsize
      have hP' : Packing H r (insert A P) := by
        constructor
        · intro S hS
          rcases mem_insert.mp hS with rfl | hh
          · exact hA
          · exact ⟨(hP.1 S hh).1, (hP.1 S hh).2.trans sdiff_subset⟩
        · intro S hS T hT hne
          rcases mem_insert.mp hS with rfl | hh <;> rcases mem_insert.mp hT with rfl | ht
          · exact (hne rfl).elim
          · exact separate _ ht
          · exact (separate _ hh).symm
          · exact hP.2 hh ht hne
      refine ⟨insert A P, hP', ?_⟩
      rw [card_insert_of_notMem hnot]
      rcases hres with enough | ⟨C,hC,hc⟩
      · exact Or.inl (by omega)
      · refine Or.inr ⟨C ∪ E, ?_, ?_⟩
        · intro S hS
          by_cases hg : S.powersetCard r ⊆ G
          · obtain ⟨e,he,hs⟩ := hC S ⟨hS.1,hg⟩
            exact ⟨e,mem_union_left _ he,hs⟩
          · obtain ⟨e,he,hn⟩ := not_subset.mp hg
            have hh : e ∈ E := by
              by_contra h
              exact hn (mem_sdiff.mpr ⟨hS.2 he,h⟩)
            exact ⟨e,mem_union_right _ hh,he⟩
        · have := card_union_le C E
          rw [Nat.mul_succ]
          omega

lemma near_extremal {n r : ℕ} (H : Finset (Finset (Fin n))) (hu : H.IsUniform r)
    (excess : H.card ≤ Hypergraph.cliqueExtremalNumber n r (r+1) + r*(r/2+1)) :
    ∃ D, H.IsCompleteHypergraphDecomposition r D ∧ D.card ≤ Hypergraph.cliqueExtremalNumber n r (r+1) := by
  classical
  by_cases hnon : ∃ S, Simplex H r S
  · obtain ⟨P,hP,hh⟩ := pack_or_hit (r/2+1) H hnon
    by_cases hbig : r/2+1 ≤ P.card
    · obtain ⟨D,hd,hcost⟩ := packing_decomposition H r hu P hP
      have := Nat.mul_le_mul_left r hbig
      exact ⟨D,hd,by omega⟩
    · obtain ⟨C,hC,hsize⟩ := hh.resolve_left hbig
      apply of_cover_and_packing H hu P C hP hC
      rw [Nat.add_mul, Nat.one_mul] at hsize
      omega
  · apply of_cover_and_packing H hu ∅ ∅ (by simp [Packing])
    · intro S hS
      exact (hnon ⟨S,hS⟩).elim
    · simp

#print axioms class_cover
#print axioms clustered
#print axioms near_extremal
end Simplex719
