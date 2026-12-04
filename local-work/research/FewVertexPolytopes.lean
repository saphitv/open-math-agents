import Mathlib

namespace FewVertexPolytopes

theorem minimal_vertices {d : ℕ} (p : Fin (d + 1) → (Fin d → ℝ))
    (h : affineSpan ℝ (Set.range p) = ⊤) : AffineIndependent ℝ p := by
  apply (affineIndependent_iff_finrank_vectorSpan_eq ℝ p (Fintype.card_fin (d + 1))).mpr
  rw [← direction_affineSpan, h, AffineSubspace.direction_top, finrank_top,
    Module.finrank_pi, Fintype.card_fin]

theorem product_simplex_bound (a b α : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : a * b ≤ α) : a + b ≤ α + 1 := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one] at h
  omega

theorem dimension_bound (P : ℕ → ℕ → Prop) (B : ℕ)
    (base : ∀ d, P d 0 → d ≤ B)
    (step : ∀ d b, B < d → P d (b + 1) → ∃ b' ≤ b, P (d - 1) b') :
    ∀ b d, P d b → d ≤ B + b := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro d hP
    cases b with
    | zero => simpa using base d hP
    | succ b =>
      by_cases hd : B < d
      · obtain ⟨b', hb', h⟩ := step d b hd hP
        have h' := ih b' (by omega) (d - 1) h
        omega
      · omega

theorem card_supports {V : Type*} [Fintype V] [DecidableEq V]
    (B K : Finset V) (seeds : V → Finset V) (F : Finset (Finset V))
    (hK : K ⊆ B) (hseeds : ∀ k ∈ K, seeds k ⊆ B ∧ k ∉ seeds k)
    (first : ∀ i ∉ B, ∃ s ∈ F, i ∈ s ∧ s ⊆ insert i K ∧ ∃ k ∈ s, k ≠ i)
    (second : ∀ i ∉ B, ∀ k ∈ K, ∃ s ∈ F, i ∈ s ∧ s ⊆ insert i (seeds k)) :
    2 * (Fintype.card V - B.card) ≤ F.card := by
  classical
  let I := Finset.univ \ B
  have outside (i : I) : i.val ∉ B := (Finset.mem_sdiff.mp i.prop).2
  have witnesses (i : I) : ∃ s t : F, s ≠ t ∧ i.val ∈ s.val ∧ i.val ∈ t.val ∧
      s.val ⊆ insert i.val B ∧ t.val ⊆ insert i.val B := by
    obtain ⟨s, hsF, his, hs, k, hks, hki⟩ := first i.val (outside i)
    have hkK : k ∈ K := (Finset.mem_insert.mp (hs hks)).resolve_left hki
    obtain ⟨t, htF, hit, ht⟩ := second i.val (outside i) k hkK
    obtain ⟨hseed, hk⟩ := hseeds k hkK
    refine ⟨⟨s, hsF⟩, ⟨t, htF⟩, ?_, his, hit, ?_, ?_⟩
    · intro heq
      have hst : s = t := congrArg Subtype.val heq
      exact hk ((Finset.mem_insert.mp (ht (hst ▸ hks))).resolve_left hki)
    · exact hs.trans (Finset.insert_subset_insert _ hK)
    · exact ht.trans (Finset.insert_subset_insert _ hseed)
  choose s t hst his hit hs ht using witnesses
  let f : I × Bool → F := fun (i, b) => if b then t i else s i
  have mem_image (i : I) (b : Bool) : i.val ∈ (f (i, b)).val := by
    cases b
    · exact his i
    · exact hit i
  have image_subset (i : I) (b : Bool) : (f (i, b)).val ⊆ insert i.val B := by
    cases b
    · exact hs i
    · exact ht i
  have hinj : Function.Injective f := by
    rintro ⟨i, b⟩ ⟨j, c⟩ heq
    have hm := image_subset j c (heq ▸ mem_image i b)
    have hij : i = j := Subtype.ext ((Finset.mem_insert.mp hm).resolve_right (outside i))
    subst j
    cases b <;> cases c
    · rfl
    · exact (hst i heq).elim
    · exact (hst i heq.symm).elim
    · rfl
  have hcard := Fintype.card_le_of_injective f hinj
  simpa [I, Finset.card_sdiff_of_subset (Finset.subset_univ B), Nat.mul_comm] using hcard

end FewVertexPolytopes

#print axioms FewVertexPolytopes.minimal_vertices
#print axioms FewVertexPolytopes.product_simplex_bound
#print axioms FewVertexPolytopes.dimension_bound
#print axioms FewVertexPolytopes.card_supports
