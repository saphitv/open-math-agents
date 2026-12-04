import Mathlib

namespace OMA.S_mo_301381

variable {A G : Type*} [LinearOrder A] [Fintype G]

/-- The permutations are applied to one schedule to remove its entire orbit. -/
def orbitOf (act : G → A → A) (x : A) : Finset A :=
  Finset.univ.image (fun g : G => act g x)

/-- Take the least unused schedule, then discard all its relabelings. -/
def fastOrbitAux (act : G → A → A) : ℕ → Finset A → Finset A
  | 0, _ => ∅
  | k + 1, X =>
      if h : X.Nonempty then
        let a := X.min' h
        insert a (fastOrbitAux act k (X \ orbitOf act a))
      else ∅

def fastOrbitReps (act : G → A → A) (X : Finset A) : Finset A :=
  fastOrbitAux act X.card X

private theorem mem_orbitOf {act : G → A → A} {a b : A} :
    b ∈ orbitOf act a ↔ ∃ g, act g a = b := by
  simp [orbitOf]

private theorem fastOrbitAux_eq_filter [Group G] {act : G → A → A}
    (hone : ∀ x, act 1 x = x) (hmul : ∀ g h x, act (g * h) x = act g (act h x))
    (k : ℕ) (X : Finset A) (hsize : X.card ≤ k)
    (hstable : ∀ g x, x ∈ X → act g x ∈ X) :
    fastOrbitAux act k X = X.filter (fun x => ∀ g, x ≤ act g x) := by
  induction k generalizing X with
  | zero =>
    have he : X = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [he, fastOrbitAux]
  | succ k ih =>
    by_cases h : X.Nonempty
    · let a := X.min' h
      let Y := X \ orbitOf act a
      have ha : a ∈ X := X.min'_mem h
      have hao : a ∈ orbitOf act a := mem_orbitOf.mpr ⟨1, hone a⟩
      have hs : Y ⊂ X := Finset.ssubset_iff.mpr
        ⟨a, by simp [Y, hao], fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | hy
          · exact ha
          · exact (Finset.mem_sdiff.mp hy).1⟩
      have hcard := Finset.card_lt_card hs
      have stableY (g : G) (x : A) (hx : x ∈ Y) : act g x ∈ Y := by
        obtain ⟨hxX,hxO⟩ := Finset.mem_sdiff.mp hx
        refine Finset.mem_sdiff.mpr ⟨hstable g x hxX, ?_⟩
        rintro hy
        obtain ⟨j,hj⟩ := mem_orbitOf.mp hy
        apply hxO
        refine mem_orbitOf.mpr ⟨g⁻¹ * j, ?_⟩
        rw [hmul, hj, ← hmul, inv_mul_cancel, hone]
      have hrec := ih Y (by omega) stableY
      rw [fastOrbitAux, dif_pos h]
      change insert a (fastOrbitAux act k Y) = _
      rw [hrec]
      ext x
      rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro (rfl | ⟨hx,hm⟩)
        · exact ⟨ha, fun g => X.min'_le _ (hstable g a ha)⟩
        · exact ⟨(Finset.mem_sdiff.mp hx).1, hm⟩
      · rintro ⟨hx,hm⟩
        by_cases ho : x ∈ orbitOf act a
        · obtain ⟨g,hg⟩ := mem_orbitOf.mp ho
          have hback : act g⁻¹ x = a := by
            rw [← hg, ← hmul, inv_mul_cancel, hone]
          exact Or.inl (le_antisymm ((hm g⁻¹).trans_eq hback) (X.min'_le _ hx))
        · exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨hx,ho⟩,hm⟩
    · have he := Finset.not_nonempty_iff_eq_empty.mp h
      simp [he, fastOrbitAux]

theorem fastOrbitReps_eq_filter [Group G] {act : G → A → A} {X : Finset A}
    (hone : ∀ x, act 1 x = x) (hmul : ∀ g h x, act (g * h) x = act g (act h x))
    (hstable : ∀ g x, x ∈ X → act g x ∈ X) :
    fastOrbitReps act X = X.filter (fun x => ∀ g, x ≤ act g x) :=
  fastOrbitAux_eq_filter hone hmul X.card X le_rfl hstable

end OMA.S_mo_301381

#print axioms OMA.S_mo_301381.fastOrbitReps_eq_filter
