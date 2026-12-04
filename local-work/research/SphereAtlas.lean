import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1

/-! Transport smooth sphere atlases and characterize smooth Poincaré on a fixed carrier. -/

namespace SphereAtlas

open PoincareConjecture OpenPartialHomeomorph
open scoped Manifold ContDiff EuclideanGeometry ContinuousMap

abbrev Sphere (n : ℕ) := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)
abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

def Standardizable (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Model n) M] : Prop :=
  Nonempty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ Sphere n)

def AtlasRigid (n : ℕ) : Prop :=
  ∀ (c : ChartedSpace (Model n) (Sphere n)), letI := c
    IsManifold (𝓡 n) ∞ (Sphere n) → Standardizable n (Sphere n)

theorem transport (n : ℕ) {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M] (e : N ≃ₜ M) :
    ∃ c : ChartedSpace (Model n) N, letI := c
      IsManifold (𝓡 n) ∞ N ∧ Nonempty (N ≃ₘ⟮𝓡 n, 𝓡 n⟯ M) := by
  let H := EuclideanSpace ℝ (Fin n)
  let c : ChartedSpace H (N) :=
    { atlas := e.transOpenPartialHomeomorph '' atlas H M
      chartAt x := e.transOpenPartialHomeomorph (chartAt H (e x))
      mem_chart_source x := mem_chart_source H (e x)
      chart_mem_atlas x := ⟨_, chart_mem_atlas H (e x), rfl⟩ }
  let : ChartedSpace H N := c
  have hs : IsManifold (𝓡 n) ∞ (N) := by
    refine { compatible := ?_ }
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    simp only [Homeomorph.transOpenPartialHomeomorph_eq_trans, trans_symm_eq_symm_trans_symm,
      trans_assoc, ← Homeomorph.symm_toOpenPartialHomeomorph]
    rw [← trans_assoc e.symm.toOpenPartialHomeomorph e.toOpenPartialHomeomorph b,
      ← Homeomorph.trans_toOpenPartialHomeomorph, Homeomorph.symm_trans_self,
      Homeomorph.refl_toOpenPartialHomeomorph, refl_trans]
    exact (contDiffGroupoid ∞ (𝓡 n)).compatible ha hb
  have hdown : ContMDiff (𝓡 n) (𝓡 n) ∞ e := by
    intro x
    let a := chartAt H (e x)
    let b := chartAt H x
    have hb : b = e.transOpenPartialHomeomorph a := rfl
    have hcomp : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (a.symm ∘ b) b.source := by
      apply contMDiffOn_chart_symm.comp contMDiffOn_chart
      change Set.MapsTo b b.source a.target
      rw [hb]
      exact (e.transOpenPartialHomeomorph a).mapsTo
    apply (hcomp.congr ?_).contMDiffAt (b.open_source.mem_nhds (mem_chart_source H x))
    intro y hy
    rw [hb] at hy ⊢
    exact (a.left_inv hy).symm
  have hup : ContMDiff (𝓡 n) (𝓡 n) ∞ e.symm := by
    intro x
    let a := chartAt H x
    let b := chartAt H (e.symm x)
    have hb : b = e.transOpenPartialHomeomorph a := by
      change e.transOpenPartialHomeomorph (chartAt H (e (e.symm x))) = _
      rw [e.apply_symm_apply]
    have hcomp : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (b.symm ∘ a) a.source := by
      apply contMDiffOn_chart_symm.comp contMDiffOn_chart
      change Set.MapsTo a a.source b.target
      rw [hb]
      exact a.mapsTo
    apply (hcomp.congr ?_).contMDiffAt (a.open_source.mem_nhds (mem_chart_source H x))
    intro y hy
    rw [hb]
    change e.symm y = e.symm (a.symm (a y))
    rw [a.left_inv hy]
  exact ⟨c, hs, ⟨⟨e.toEquiv, hdown, hup⟩⟩⟩

theorem rigid_of_smooth (n : ℕ) (h : SmoothConjectureFor.{0} n) : AtlasRigid n := by
  intro c hc
  let _ := c
  let _ := hc
  exact h (Sphere n) (Homeomorph.refl (Sphere n)).toHomotopyEquiv

theorem standardizable_of_diffeomorph (n : ℕ) {N M : Type} [TopologicalSpace N]
    [TopologicalSpace M] [ChartedSpace (Model n) N] [ChartedSpace (Model n) M]
    (f : N ≃ₘ⟮𝓡 n, 𝓡 n⟯ M) (h : Standardizable n N) : Standardizable n M := by
  obtain ⟨d⟩ := h
  exact ⟨f.symm.trans d⟩

theorem smooth_iff_rigid (n : ℕ) (htop : ConjectureFor n) :
    SmoothConjectureFor.{0} n ↔ AtlasRigid n := by
  refine ⟨rigid_of_smooth n, ?_⟩
  intro hr M top haus charts smooth he
  obtain ⟨e⟩ := htop M he
  obtain ⟨c, hc, ⟨f⟩⟩ := transport n e.symm
  exact @standardizable_of_diffeomorph n (Sphere n) M _ top c charts f (hr c hc)

theorem not_smooth_of_pair (n : ℕ) {M N : Type}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace N] [T2Space N] [ChartedSpace (Model n) N] [IsManifold (𝓡 n) ∞ N]
    (f : M ≃ₜ Sphere n) (g : N ≃ₜ Sphere n)
    (apart : IsEmpty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N)) : ¬ SmoothConjectureFor.{0} n := by
  intro h
  obtain ⟨a⟩ := h M f.toHomotopyEquiv
  obtain ⟨b⟩ := h N g.toHomotopyEquiv
  exact apart.false (a.trans b.symm)

#print axioms SphereAtlas.not_smooth_of_pair
#print axioms SphereAtlas.smooth_iff_rigid
end SphereAtlas
