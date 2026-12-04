from pathlib import Path
work=Path('.oma/work')
ns='OMA.R_oeis_a342065_R1'
algebra='''(let y : ℚ[X] := 2 * X + 1
   Irreducible (X : ℚ[X]) ∧ Irreducible y ∧
     Irreducible (y^2 + y + 1) ∧ Irreducible (y^6 + y^3 + 1))'''
local='''(∀ r : ℕ, r.Prime → ∃ t : ℕ,
    let p := 2*t+1
    ¬ r ∣ t*p*(p^2+p+1)*(p^6+p^3+1))'''
checks=algebra+' ∧\n  '+local
count=(work/'A342065Divisors.lean').read_text().split('theorem four_prime_divisors')[1]
red=f'''import OMAStatements.S_oeis_a342065

-- Credit: @saphitv
-- Robert Israel records the conditional prime-tuple argument in OEIS A342065.
namespace {ns}

open Polynomial

/-- The instance of Schinzel's hypothesis H for these four polynomials. -/
def H1 : Prop :=
  ({checks}) →
  ∀ N : ℕ, ∃ t : ℕ, N < t ∧
    let p := 2*t+1
    t.Prime ∧ p.Prime ∧ (p^2+p+1).Prime ∧ (p^6+p^3+1).Prime

/-- The four polynomials are irreducible over the rationals and have no fixed prime divisor
of their product. -/
def H2 : Prop :=
  {checks}

private theorem four_prime_divisors{count.strip(chr(10))}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a342065.main := by
  intro primeValues polynomialChecks
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨t, ht, htPrime, hp, hr, hs⟩ := primeValues polynomialChecks (max N 2)
  let p := 2*t+1
  have ht2 : 2 < t := (le_max_right _ _).trans_lt ht
  have htp : t < p := by dsimp [p]; omega
  have hpr : p < p^2+p+1 := by omega
  have hrs : p^2+p+1 < p^6+p^3+1 := by
    have h1 : 1 < p := by omega
    have h23 : p^2 < p^3 := Nat.pow_lt_pow_right h1 (by decide)
    have h16 : p^1 < p^6 := Nat.pow_lt_pow_right h1 (by decide)
    simp only [pow_one] at h16
    omega
  have hfactor : p^9 - 1 = 2*t*(p^2+p+1)*(p^6+p^3+1) := by
    have h : p^9 = 2*t*(p^2+p+1)*(p^6+p^3+1) + 1 := by
      dsimp [p]
      ring
    omega
  refine ⟨p, ⟨hp, ?_⟩, ((le_max_left _ _).trans_lt ht).trans htp⟩
  rw [hfactor]
  exact four_prime_divisors Nat.prime_two htPrime hr hs ht2 (htp.trans hpr) hrs

end {ns}
'''
Path('reductions/oeis-a342065.R1.lean').write_text(red)
proof=['import OMAReductions.R_oeis_a342065_R1','-- Credit: @saphitv\nopen Polynomial']
for file,name in [('Irred','four_irreducible'),('Local','four_admissible')]:
 s=(work/('A342065'+file+'.lean')).read_text().split('theorem '+name)[1].strip('\n')
 proof.append('private theorem '+name+s)
proof.append(f'theorem OMA.solution : {ns}.H2 :=\n  ⟨four_irreducible, four_admissible⟩')
Path('proofs/oeis-a342065.R1.H2.lean').write_text('\n\n'.join(proof)+'\n')
