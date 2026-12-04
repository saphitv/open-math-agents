import Mathlib

namespace PlaneRecovery

open scoped Finset

abbrev Point := ℝ × ℝ × ℝ
abbrev Flat := AffineSubspace ℝ Point

noncomputable def grid (X Y Z : Finset ℝ) : Finset Point := X ×ˢ (Y ×ˢ Z)

noncomputable def points (X Y Z : Finset ℝ) (P : Flat) : Finset Point := by
  classical
  exact (grid X Y Z).filter (fun p => p ∈ P)

structure Matches (X Y Z : Finset ℝ) (P : Flat) (S : Finset Point) : Prop where
  plane : Module.finrank ℝ P.direction = 2
  projX : S.image Prod.fst = X
  projY : S.image (fun p => p.2.1) = Y
  projZ : S.image (fun p => p.2.2) = Z
  cardX : S.card = X.card
  cardY : S.card = Y.card
  cardZ : S.card = Z.card

noncomputable def candidates (X Y Z : Finset ℝ) : Finset Flat := by
  classical
  exact ((grid X Y Z).powersetCard 3).image (fun T : Finset Point => affineSpan ℝ (T : Set Point))

noncomputable def recover (A X Y Z : Finset ℝ) : Finset (Flat × Finset Point) := by
  classical
  exact ((candidates A Y Z).filter (fun P => Matches X Y Z P (points X Y Z P))).image
    (fun P => (P, points X Y Z P))

lemma sound {A X Y Z : Finset ℝ} {P : Flat} {S : Finset Point}
    (h : (P, S) ∈ recover A X Y Z) : Matches X Y Z P S ∧ ∀ p ∈ S, p ∈ P := by
  classical
  obtain ⟨Q, hQ, hEq⟩ := Finset.mem_image.mp h
  change (Q, points X Y Z Q) = (P, S) at hEq
  cases hEq
  refine ⟨(Finset.mem_filter.mp hQ).2, fun p hp => ?_⟩
  exact (Finset.mem_filter.mp hp).2

lemma injective_projections {X Y Z : Finset ℝ} {P : Flat} {S : Finset Point}
    (h : Matches X Y Z P S) : Set.InjOn Prod.fst (S : Set Point) ∧
    Set.InjOn (fun p => p.2.1) (S : Set Point) ∧ Set.InjOn (fun p => p.2.2) (S : Set Point) := by
  classical
  exact ⟨Finset.card_image_iff.mp ((congrArg Finset.card h.projX).trans h.cardX.symm),
    Finset.card_image_iff.mp ((congrArg Finset.card h.projY).trans h.cardY.symm),
    Finset.card_image_iff.mp ((congrArg Finset.card h.projZ).trans h.cardZ.symm)⟩

lemma complete {A X Y Z : Finset ℝ} {P : Flat} {S T : Finset Point}
    (hS : S = points X Y Z P) (hM : Matches X Y Z P S)
    (hTA : T ⊆ grid A Y Z) (hT : T.card = 3) (hP : affineSpan ℝ (T : Set Point) = P) :
    (P, S) ∈ recover A X Y Z := by
  classical
  subst S
  apply Finset.mem_image.mpr
  refine ⟨P, Finset.mem_filter.mpr ⟨?_, hM⟩, rfl⟩
  unfold candidates
  apply (Finset.mem_image (f := fun T : Finset Point => affineSpan ℝ (T : Set Point))).mpr
  refine ⟨T, Finset.mem_powersetCard.mpr ⟨hTA, hT⟩, hP⟩

lemma candidate_count (X Y Z : Finset ℝ) :
    (candidates X Y Z).card ≤ (X.card * (Y.card * Z.card)).choose 3 := by
  classical
  calc
    (candidates X Y Z).card ≤ ((grid X Y Z).powersetCard 3).card := by
      unfold candidates
      exact Finset.card_image_le
    _ = (X.card * (Y.card * Z.card)).choose 3 := by simp [grid]

/-- Off-diagonal residuals characterize spurious grid points in a graph plane. -/
lemma noExtra {n : ℕ} (x y : Fin n → ℝ) (a b c : ℝ) (P : Flat)
    (hPlane : ∀ p : Point, p ∈ P ↔ p.2.2 = a * p.1 + b * p.2.1 + c)
    (hSep : ∀ i j k, a * (x i - x k) + b * (y j - y k) = 0 → i = k ∧ j = k) :
    let z i := a * x i + b * y i + c
    points (Finset.univ.image x) (Finset.univ.image y) (Finset.univ.image z) P =
      Finset.univ.image (fun i => (x i, y i, z i)) := by
  classical
  intro z
  ext p
  constructor
  · intro hp
    obtain ⟨hpGrid, hpPlane⟩ := Finset.mem_filter.mp hp
    simp only [grid, Finset.mem_product, Finset.mem_image, Finset.mem_univ, true_and] at hpGrid
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩⟩ := hpGrid
    have h := (hPlane p).1 hpPlane
    rw [← hi, ← hj, ← hk] at h
    have hres : a * (x i - x k) + b * (y j - y k) = 0 := by
      dsimp [z] at h
      linarith
    obtain ⟨hiEq, hjEq⟩ := hSep i j k hres
    subst i
    subst j
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, Prod.ext hi (Prod.ext hj hk)⟩
  · intro hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨?_, (hPlane _).2 rfl⟩
    simp only [grid, Finset.mem_product, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨i, rfl⟩, ⟨i, rfl⟩, ⟨i, rfl⟩⟩

#print axioms sound
#print axioms injective_projections
#print axioms complete
#print axioms candidate_count
#print axioms noExtra

end PlaneRecovery
