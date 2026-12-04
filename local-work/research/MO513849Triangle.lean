import OMAStatements.S_mo_513849

open OMA.S_mo_513849
open scoped BigOperators
namespace PaletteRamsey

abbrev Word (k : ℕ) := Fin k → Fin 3
def palette {k : ℕ} (u : Word k) : Finset (Fin k) := Finset.univ.filter (fun i => u i = 2)
def layer (k t : ℕ) := {u : Word k // (palette u).card = t}

axiom cross_exists (k : ℕ) (hk : 0 < k) : ∃ C : Word k → Word k → Fin k, ∀ u v, (¬ palette u ⊆ palette v) → (¬ palette v ⊆ palette u) → C u v = C v u ∧ ((u (C u v) = 2) ↔ v (C u v) ≠ 2) ∧ (∀ u', palette u' = palette u → C u' v = C u v → u (C u v) ≠ 2 → u' (C u v) = u (C u v))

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

end PaletteRamsey
