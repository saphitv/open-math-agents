import Mathlib

namespace OMA.S_mo_310646
open MeasureTheory Set

/-- Counterclockwise angle from the chosen base ray, represented in [0, 2π). -/
noncomputable def angleFrom (o : ℂ) (β : ℝ) (z : ℂ) : ℝ :=
  let s := Complex.arg ((z-o) * Complex.exp (-((β : ℂ) * Complex.I)))
  if 0 ≤ s then s else s + 2*Real.pi

noncomputable def sectorArea (K : Set ℂ) (o : ℂ) (β a b : ℝ) : ℝ :=
  volume.real (K ∩ (angleFrom o β ⁻¹' Ico a b))

noncomputable def swept (K : Set ℂ) (o : ℂ) (β t : ℝ) : ℝ :=
  volume.real (K ∩ (angleFrom o β ⁻¹' Iio t))

/-- Four ordered ray directions and their opposites form eight equal sectors. -/
def Eight (W : ℝ → ℝ → ℝ) (P d : ℝ) : Prop :=
  ∃ u : Fin 5 → ℝ, u 0 = 0 ∧ u 4 = P ∧ StrictMono u ∧ ∀ i : Fin 4,
    W (u i.castSucc) (u i.succ) = d ∧ W (P+u i.castSucc) (P+u i.succ) = d

/-- Swept areas of interior rays whose full line bisects the area. -/
def bisectingLevels (F : ℝ → ℝ) (P d : ℝ) : Set ℝ :=
  {v | ∃ t ∈ Ioo 0 P, F t = v ∧ F (P+t) - F t = 4*d}

end OMA.S_mo_310646
