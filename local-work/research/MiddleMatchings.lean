import Mathlib

namespace MiddleMatchings

/-- Ordered representatives of assignments from a list of left vertices to available right vertices. -/
def assignments {α β : Type} [DecidableEq β] (r : α → β → Prop) [DecidableRel r] :
    List α → Finset β → Finset (List β)
  | [], B => if B = ∅ then {[]} else ∅
  | a :: as, B => (B.filter (r a)).biUnion fun b =>
      (assignments r as (B.erase b)).image (List.cons b)

theorem mem_assignments {α β : Type} [DecidableEq β] (r : α → β → Prop) [DecidableRel r]
    (xs : List α) (B : Finset β) (ys : List β) :
    ys ∈ assignments r xs B ↔ ys.Nodup ∧ ys.toFinset = B ∧ List.Forall₂ r xs ys := by
  induction xs generalizing B ys with
  | nil =>
      cases ys with
      | nil => by_cases h : B = ∅ <;> simp [assignments, h, eq_comm]
      | cons y ys => by_cases h : B = ∅ <;> simp [assignments, h]
  | cons a as ih =>
      cases ys with
      | nil => simp [assignments]
      | cons b bs =>
          constructor
          · intro h
            rw [assignments, Finset.mem_biUnion] at h
            obtain ⟨c, hc, h⟩ := h
            obtain ⟨ys, hys, heq⟩ := Finset.mem_image.mp h
            cases heq
            obtain ⟨hmem, hab⟩ := Finset.mem_filter.mp hc
            obtain ⟨hnd, hB, hrel⟩ := (ih _ _).mp hys
            have hnot : b ∉ bs := by
              intro hh
              have : b ∈ bs.toFinset := List.mem_toFinset.mpr hh
              rw [hB] at this
              exact Finset.notMem_erase b B this
            exact ⟨List.nodup_cons.mpr ⟨hnot, hnd⟩,
              by rw [List.toFinset_cons, hB, Finset.insert_erase hmem], .cons hab hrel⟩
          · rintro ⟨hnd, hB, hrel⟩
            rw [assignments, Finset.mem_biUnion]
            have hnd := List.nodup_cons.mp hnd
            rw [List.toFinset_cons] at hB
            cases hrel with
            | cons hab hrel =>
                refine ⟨b, Finset.mem_filter.mpr ⟨by rw [← hB]; simp, hab⟩,
                  Finset.mem_image.mpr ⟨bs, (ih _ _).mpr ⟨hnd.2, ?_, hrel⟩, rfl⟩⟩
                rw [← hB, Finset.erase_insert (by simpa only [List.mem_toFinset] using hnd.1)]

/-- All subsets of size `k`, in a fixed order. -/
def levelList (m k : ℕ) : List (Finset (Fin m)) :=
  (((List.finRange m).sublistsLen k).map List.toFinset).dedup

lemma levelList_nodup (m k : ℕ) : (levelList m k).Nodup := List.nodup_dedup _

lemma mem_levelList {m k : ℕ} (S : Finset (Fin m)) : S ∈ levelList m k ↔ S.card = k := by
  simp only [levelList, List.mem_dedup, List.mem_map, List.mem_sublistsLen]
  constructor
  · rintro ⟨l, ⟨hsub, hlen⟩, rfl⟩
    rw [List.toFinset_card_of_nodup (hsub.nodup (List.nodup_finRange m)), hlen]
  · intro hcard
    let l := (List.finRange m).filter (fun a => decide (a ∈ S))
    have hnd : l.Nodup := (List.nodup_finRange m).filter _
    have heq : l.toFinset = S := by ext a; simp [l]
    exact ⟨l, ⟨List.filter_sublist, by rwa [← List.toFinset_card_of_nodup hnd, heq]⟩, heq⟩

/-- The column choices of perfect matchings in the fixed order of the lower level. -/
def middleAssignments (k : ℕ) : Finset (List (Finset (Fin (2*k + 1)))) :=
  assignments (· ⊆ ·) (levelList (2*k + 1) k)
    ((Finset.univ : Finset (Fin (2*k + 1))).powersetCard (k + 1))

lemma mem_middleAssignments {k : ℕ} (ys : List (Finset (Fin (2*k + 1)))) :
    ys ∈ middleAssignments k ↔ ys.Nodup ∧
    (∀ S : Finset (Fin (2*k + 1)), S ∈ ys ↔ S.card = k + 1) ∧
    List.Forall₂ (· ⊆ ·) (levelList (2*k + 1) k) ys := by
  unfold middleAssignments
  rw [mem_assignments]
  have h : ys.toFinset = ((Finset.univ : Finset (Fin (2*k + 1))).powersetCard (k + 1)) ↔
      ∀ S : Finset (Fin (2*k + 1)), S ∈ ys ↔ S.card = k + 1 := by
    rw [Finset.ext_iff]
    simp
  rw [h]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem small_counts : (middleAssignments 0).card = 1 ∧ (middleAssignments 1).card = 2 ∧
    (middleAssignments 2).card = 60 := by
  decide +kernel

abbrev Level (m t : ℕ) := {S : Finset (Fin m) // S.card = t}

/-- A perfect matching is an inclusion-preserving bijection between the two levels. -/
abbrev Perfect (k : ℕ) :=
  {f : Level (2*k + 1) k ≃ Level (2*k + 1) (k + 1) // ∀ S, S.val ⊆ (f S).val}

private noncomputable def indexed {m t : ℕ} (xs : List (Finset (Fin m)))
    (hnd : xs.Nodup) (hall : ∀ S : Finset (Fin m), S ∈ xs ↔ S.card = t) :
    Fin xs.length ≃ Level m t :=
  (List.Nodup.getEquiv xs hnd).trans (Equiv.subtypeEquivRight hall)

private noncomputable def lowerIndex (k : ℕ) :
    Fin (levelList (2*k + 1) k).length ≃ Level (2*k + 1) k :=
  indexed _ (levelList_nodup _ _) mem_levelList

private lemma lowerIndex_apply (k : ℕ) (i : Fin (levelList (2*k + 1) k).length) :
    (lowerIndex k i).val = (levelList (2*k + 1) k).get i := rfl

private theorem valid {k : ℕ} (A : ↥(middleAssignments k)) :
    A.val.Nodup ∧ (∀ S : Finset (Fin (2*k + 1)), S ∈ A.val ↔ S.card = k + 1) ∧
    List.Forall₂ (· ⊆ ·) (levelList (2*k + 1) k) A.val :=
  (mem_middleAssignments A.val).mp A.property

private noncomputable def toPerfect {k : ℕ} (A : ↥(middleAssignments k)) : Perfect k := by
  let E := indexed A.val (valid A).1 (valid A).2.1
  let C := finCongr (valid A).2.2.length_eq
  refine ⟨(lowerIndex k).symm.trans (C.trans E), fun S => ?_⟩
  obtain ⟨i, rfl⟩ := (lowerIndex k).surjective S
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  exact (valid A).2.2.get i.isLt (C i).isLt

private lemma toPerfect_apply {k : ℕ} (A : ↥(middleAssignments k))
    (i : Fin (levelList (2*k + 1) k).length) :
    ((toPerfect A).val (lowerIndex k i)).val =
      A.val.get ((finCongr (valid A).2.2.length_eq) i) := by
  simp only [toPerfect, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

private noncomputable def ofPerfect {k : ℕ} (f : Perfect k) : ↥(middleAssignments k) := by
  let choices := List.ofFn (fun i => (f.val (lowerIndex k i)).val)
  refine ⟨choices, (mem_middleAssignments choices).mpr ⟨?_, ?_, ?_⟩⟩
  · exact List.nodup_ofFn.mpr (fun _ _ h => (lowerIndex k).injective (f.val.injective (Subtype.ext h)))
  · intro S
    rw [show choices = List.ofFn (fun i => (f.val (lowerIndex k i)).val) from rfl, List.mem_ofFn]
    constructor
    · rintro ⟨i, rfl⟩
      exact (f.val (lowerIndex k i)).property
    · intro h
      obtain ⟨i, hi⟩ := ((lowerIndex k).trans f.val).surjective ⟨S, h⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  · refine List.forall₂_iff_get.mpr ⟨by simp [choices], fun i hi hj => ?_⟩
    simpa [choices, List.get_ofFn, lowerIndex_apply] using f.property (lowerIndex k ⟨i, hi⟩)

noncomputable def matchingEquiv (k : ℕ) : ↥(middleAssignments k) ≃ Perfect k where
  toFun := toPerfect
  invFun := ofPerfect
  left_inv A := by
    apply Subtype.ext
    refine List.ext_get (by simpa [ofPerfect] using (valid A).2.2.length_eq) ?_
    intro i hi hj
    simp only [ofPerfect, List.get_ofFn, toPerfect_apply]
    rfl
  right_inv f := by
    apply Subtype.ext
    apply Equiv.ext
    intro S
    obtain ⟨i, rfl⟩ := (lowerIndex k).surjective S
    apply Subtype.ext
    rw [toPerfect_apply]
    simp only [ofPerfect, List.get_ofFn]
    rfl

lemma card_perfect (k : ℕ) : Nat.card (Perfect k) = (middleAssignments k).card := by
  rw [← Nat.card_congr (matchingEquiv k), Nat.card_eq_fintype_card, Fintype.card_coe]

theorem evaluated : Nat.card (Perfect 0) = 1 ∧ Nat.card (Perfect 1) = 2 ∧
    Nat.card (Perfect 2) = 60 := by
  simpa only [card_perfect] using small_counts

#print axioms mem_middleAssignments
#print axioms small_counts
#print axioms evaluated

end MiddleMatchings
