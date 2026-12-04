import OMAReductions.R_Erdos719_erdos_719_R1

/-!
# Packing simplices above the extremal number

Each edge-disjoint simplex saves r parts. When all remaining simplices share
an edge pairwise, H1 bounds the cost of destroying all of them. Peeling off
simplices before this last step proves the desired decomposition throughout
the range of at most r * (⌊r/2⌋ + 1) excess edges. H2 asks for a packing
only above that range.
-/

-- Credit: @saphitv

namespace OMA.R_Erdos719_erdos_719_R1_H2_R1

open Finset

/-- A pairwise edge-intersecting family of simplices is hit by at most
⌊(r+3)/2⌋ faces of size r. -/
def H1 : Prop :=
  ∀ (n r : ℕ), 3 ≤ r → ∀ F : Finset (Finset (Fin n)), F.IsUniform (r+1) →
    (∀ A ∈ F, ∀ B ∈ F, r ≤ (A ∩ B).card) →
    ∃ C : Finset (Finset (Fin n)),
      (∀ S ∈ F, ∃ e ∈ C, e ∈ S.powersetCard r) ∧ 2*C.card ≤ r+3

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

theorem finite_class_cover : H1 := by
  intro n r _ F hu ho
  exact class_cover F hu ho

#print axioms finite_class_cover
end OMA.R_Erdos719_erdos_719_R1_H2_R1
