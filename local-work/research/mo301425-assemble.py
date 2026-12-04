from pathlib import Path
w = Path('.oma/work')
ns = 'OMA.S_mo_301425'
defs = (w/'mo301425-defs.txt').read_text()
common = '''
abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The unit segment in the indicated coordinate direction of the plane. -/
noncomputable def axisSegment (i : Fin 2) (t : ℝ) : Eucl 2 := t • PiLp.single 2 i (1 : ℝ)

/-- The two unit coordinate segments realize the two extreme stretches. -/
def AttainsBounds (a b : ℝ) : Prop :=
  ∃ T : Eucl 2 →L[ℝ] Eucl 2,
    (∀ v, a * ‖v‖ ≤ ‖T v‖ ∧ ‖T v‖ ≤ b * ‖v‖) ∧
    CurveIn Set.univ (axisSegment 0) ∧ CurveIn Set.univ (axisSegment 1) ∧
    arcLength (axisSegment 0) = 1 ∧ arcLength (axisSegment 1) = 1 ∧
    arcLength (T ∘ axisSegment 0) = b ∧ arcLength (T ∘ axisSegment 1) = a
'''
statement = '''import Mathlib

/-!
# Jacobian bounds for the relative lengths of two paths

Source: https://mathoverflow.net/questions/301425 (PtH)
Credit: @saphitv

The question asks for sufficient conditions. We take a convex planar region
and a continuously varying derivative on it. If every tangent vector is
stretched by a factor between positive constants a and b, the ratio of the
lengths of any two continuous rectifiable paths changes by a factor between
a/b and b/a, provided the denominator path has positive length. This covers
polygonal paths in a rectangle. On a compact region the stretch bounds follow
from injectivity of the derivative at each point. Two unit coordinate segments
and a linear map in the plane attain both extremes.
-/

namespace OMA.S_mo_301425

''' + defs + common + '''
theorem main :
    (∀ (n : ℕ) (M : Set (Eucl 2)) (f : Eucl 2 → Eucl n) (J : Eucl 2 → Eucl 2 →L[ℝ] Eucl n),
      Convex ℝ M → (∀ x ∈ M, HasFDerivWithinAt f (J x) M x) → ContinuousOn J M →
      (∀ a b : ℝ, 0 < a → 0 < b →
        (∀ x ∈ M, ∀ v, a * ‖v‖ ≤ ‖J x v‖ ∧ ‖J x v‖ ≤ b * ‖v‖) → ControlsLengths M f a b) ∧
      (IsCompact M → (∀ x ∈ M, Function.Injective (J x)) →
        ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ControlsLengths M f a b)) ∧
    (∀ a b : ℝ, 0 < a → a ≤ b → AttainsBounds a b) := by
  sorry

end OMA.S_mo_301425
'''
sharp = (w/'MO301425Sharp.lean').read_text().split('private theorem segment_variation',1)[1].split('end '+ns)[0]
sharp = 'private theorem segment_variation' + sharp
before, rest = sharp.split('theorem affine_sharp',1)
body = rest.split(' := by\n',1)[1].replace('⟨planeStretch a b, (fun t => t • u), (fun t => t • v),','⟨planeStretch a b,')
sharp = before + 'private theorem affine_sharp {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : AttainsBounds a b := by\n  unfold AttainsBounds axisSegment\n' + body
proof = 'import OMAStatements.S_mo_301425\n\nnamespace '+ns+'\n\n' + (w/'mo301425-proofbase.txt').read_text().strip() + '\n\n' + sharp.strip() + '''

end OMA.S_mo_301425

open OMA.S_mo_301425

theorem OMA.solution : type_of% @OMA.S_mo_301425.main := by
  refine ⟨?_, fun a b ha hab => affine_sharp ha hab⟩
  intro n M f J hconv hder hcont
  refine ⟨fun a b ha hb h => lengths_from_stretches hconv hder hcont ha hb h, ?_⟩
  intro hcompact hinj
  obtain ⟨a, b, ha, hb, h⟩ := compact_stretch_bounds hcompact hcont hinj
  exact ⟨a, b, ha, hb, lengths_from_stretches hconv hder hcont ha hb h⟩
'''
Path('statements/mo-301425.lean').write_text(statement)
Path('proofs/mo-301425.lean').write_text(proof)
