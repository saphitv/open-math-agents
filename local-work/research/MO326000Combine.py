from pathlib import Path
proot=Path('.oma/work')
batched=['ODE','Energy','Integral','Assembly']
parts=['''import OMAStatements.S_mo_326000

-- Credit: @saphitv
open Polynomial MeasureTheory OMA.S_mo_326000
''']
for name in batched:
    src=(proot / ('MO326000'+name+'.lean')).read_text().splitlines()
    body=[line for line in src if not (line.startswith(('import ', 'namespace ', 'open ', 'end OMA.S_mo_326000')) or line.strip()=='trace_state')]
    part='\n'.join(body).strip().replace('«λr»','eigenvalue')
    import re
    part=re.sub(r'^(?:lemma|theorem) ', 'private lemma ',part,flags=re.M)
    descriptions = {
        'ODE':'The ratio of consecutive even coefficients gives the differential equation.',
        'Energy':'The energy decreases up to zero and increases afterwards.',
        'Integral':'',
        'Assembly':'The quartic weight and its derivative vanish at both ends of the interval.',
    }
    if descriptions[name]:
        part = '-- ' + descriptions[name] + '\n' + part
    parts.append(part)
parts.append('''theorem OMA.solution : type_of% @OMA.S_mo_326000.main := by
  intro σ hσ a b _ hab _
  let d := 2*σ+2
  let w := window a b
  let Q := ((w * (1-X^2)).derivative + C d * X * w).derivative
  obtain ⟨c, hc, hbound⟩ := uniform_from_energy a b hab Q
  refine ⟨min c (b-a), lt_min hc (sub_pos.mpr hab), ?_⟩
  intro k _
  by_cases hk : k = 0
  · subst k
    simp [phi_degree_zero]
  · have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    let l := 4*(k:ℝ)*(k+σ+1/2)
    have hl : 1 ≤ l := by
      dsimp [l]
      nlinarith [mul_nonneg (show 0 ≤ (k:ℝ) by positivity) hσ.le,
        mul_nonneg (sub_nonneg.mpr hk') (show (0:ℝ) ≤ k by positivity)]
    have hp := phi_ode σ k
    have he := ode_energy (phi σ k) d l (by dsimp [d]; linarith) (by linarith) (phi_value_zero σ k) hp
    obtain ⟨hwa, hwb, hda, hdb⟩ := window_ends a b
    have hi := ode_weighted_integral (phi σ k) w a b d l hwa hwb hda hdb hp (by linarith)
    exact (min_le_left _ _).trans (hbound (phi σ k) l hl he hi)
''')
Path('proofs/mo-326000.lean').write_text('\n\n'.join(p.strip() for p in parts)+'\n')
