from pathlib import Path
head='''import Mathlib

/-!
# Eight equal-area pieces from four concurrent lines

Source: https://mathoverflow.net/questions/310646
Credit: @saphitv

Identify the Euclidean plane with the complex plane. Fix an interior point and
a base ray of angle β. Let F(t) be the area swept out by rotating the ray
counterclockwise through t. The base line must halve the total area A. In the
first half-turn, find the rays where F reaches A/8, 2A/8, and 3A/8. The
criterion checks whether the three corresponding full lines also bisect the
body. A body admits the requested partition exactly when some interior point
and base ray pass this test.

The second conclusion gives a necessary half-plane depth bound at the point.
Starting angles from 0 to π cover one side of every line through it. The
complementary sides satisfy the same bounds. Half-open sectors count each ray
once; their boundaries have planar area zero.
-/

'''
s=Path('.oma/work/MO310646Defs.lean').read_text().split('namespace OMA.S_mo_310646',1)[1].rsplit('end OMA.S_mo_310646',1)[0]
s=s[:s.index('/-- Swept areas of interior rays')]
tail='''/-- Generalized inverse of swept area on the first half-turn. The test below
explicitly checks attainment. -/
noncomputable def cutAtArea (F : ℝ → ℝ) (v : ℝ) : ℝ :=
  sInf {t : ℝ | t ∈ Icc 0 Real.pi ∧ F t = v}

theorem main : ∀ (K : Set ℂ), IsCompact K → Convex ℝ K →
    ∀ o ∈ interior K, ∀ β : ℝ,
    let A := volume.real K
    let F := swept K o β
    let W := sectorArea K o β
    let d := A/8
    (Eight W Real.pi d ↔ F Real.pi = 4*d ∧
      ∀ v ∈ ({d, 2*d, 3*d} : Finset ℝ),
        let t := cutAtArea F v
        t ∈ Ioo 0 Real.pi ∧ F t = v ∧ W t (Real.pi+t) = 4*d) ∧
    (Eight W Real.pi d → ∀ t ∈ Icc 0 Real.pi,
      3*d ≤ W t (Real.pi+t) ∧ W t (Real.pi+t) ≤ 5*d) := by
  sorry

end OMA.S_mo_310646
'''
Path('statements/mo-310646.lean').write_text(head+'namespace OMA.S_mo_310646'+s+tail)
