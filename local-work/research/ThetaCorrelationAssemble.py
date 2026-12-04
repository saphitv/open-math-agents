from pathlib import Path
d=Path('.oma/work')
parent='WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R1'
target=parent+'.H2'
rid=target+'.R3'
ns='OMA.R_'+rid.replace('.','_')
module='OMAReductions.R_'+parent.replace('.','_')
prefix=f'''import {module}

/-!
# A scalar criterion for theta reciprocity

The logarithmic profile turns weight-two inversion into ordinary signed reflection.
Equality in the real correlation bound detects a single sign on the entire line.
When the energy is nonzero, its first moment determines the only possible center.
The two hypotheses concern the actual elliptic-curve profile.
-/

-- Credit: @saphitv
namespace {ns}

open MeasureTheory

'''
family='''∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let W := fun t : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n*x) : ℂ)
    let F := fun t : ℝ ↦ (Real.exp t : ℂ) * θ (Real.exp t)
'''
H1=family+'''    Continuous F ∧ Integrable (fun t : ℝ ↦ ‖F t‖^2) ∧
      Integrable (fun t : ℝ ↦ t * ‖F t‖^2)'''
H2=family+'''    let S := ∫ t : ℝ, ‖F t‖^2
    let a := (∫ t : ℝ, t * ‖F t‖^2) / S
    (∫ t : ℝ, inner ℝ (F t) (F (2*a-t)))^2 = S^2'''
hyps='''/-- Continuity and finite zeroth and first moments of the energy in logarithmic coordinates. -/
def H1 : Prop := '''+H1+'''

/-- The real correlation with reflection about the energy centroid has full magnitude. -/
def H2 : Prop := '''+H2+'\n\n'
eq=(d/'ThetaCorrelationEquality.lean').read_text().split('theorem theta_reflection',1)[1]
eq='theorem theta_reflection'+eq.strip('\n')
cent=(d/'ThetaEnergyCenter.lean').read_text().split('namespace ThetaEnergy\n')[1].split('/-- A modulus')[0].strip()
criterion=(d/'ThetaCanonicalCriterion.part').read_text().strip()
bridge=(d/'ThetaLogBridge.lean').read_text().split('/-- Reflection about',1)[1].split('\nend ThetaLogBridge')[0]
bridge='/-- Reflection about'+bridge
bridge=bridge.replace('profile θ (2 * a - t)', '((Real.exp (2 * a - t) : ℂ) * θ (Real.exp (2 * a - t)))').replace('profile θ t','((Real.exp t : ℂ) * θ (Real.exp t))').replace('[profile, ', '[')
main='''theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1.H2 := by
  intro regular saturated K _ _ _ E _
'''+family.split('[E.IsElliptic],\n')[1].replace('    let','  let').replace('      Real.exp','    Real.exp')+'''  obtain ⟨hc, hi, hm⟩ := regular K E
  obtain ⟨a, hpos | hneg⟩ := (canonical_correlation_iff F hc hi hm).mp (saturated K E)
  · refine ⟨Real.exp (2*a), Real.exp_pos _, 1, Or.inl rfl, ?_⟩
    apply (reflection_iff_reciprocity θ a 1).mp
    simpa only [one_mul] using hpos
  · refine ⟨Real.exp (2*a), Real.exp_pos _, -1, Or.inr rfl, ?_⟩
    apply (reflection_iff_reciprocity θ a (-1)).mp
    simpa only [neg_one_mul] using hneg
'''
Path('reductions/'+rid+'.lean').write_text(prefix+hyps+'\n\n'.join((eq,cent,criterion,bridge.strip(),main.strip()))+'\n\nend '+ns+'\n')
(d/'ThetaCanonicalStandalone.lean').write_text('import Mathlib\nopen MeasureTheory\n\n'+'\n\n'.join((eq,cent,criterion,bridge.strip()))+'\n')
