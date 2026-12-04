from pathlib import Path
p=Path('reductions/mo-325886.R1.lean')
d=Path('.oma/work')
p0=d/'MO325886NamedReduction.lean'
if not p0.exists():p0.write_text(p.read_text())
s=p0.read_text()
defs='''  let w (n : ℕ) : ℚ := ∏ k ∈ Finset.range n, (2*(k : ℚ)+1)/(2*(k+1))
  let u (i : ℕ) : ℚ := i + 1/4
  let v (j : ℕ) : ℚ := j + 3/4
  let row (i : ℕ) := w i * u i
  let col (j : ℕ) := (2*j+1 : ℚ) * w j
'''
mat='''  let A (M : ℕ) (q : ℝ) : Matrix (Fin M) (Fin M) ℝ := fun i j =>
    ((row i.val * col j.val / (u i.val ^ 2 - v j.val ^ 2) : ℚ) : ℝ) * q^(i.val+j.val+1)
'''
wf='''  let vand (f : ℕ → ℚ) (s : Finset ℕ) := ∏ i ∈ s, ∏ j ∈ s.filter (i < ·), (f j - f i)
  let weight (r c : Finset ℕ) : ℚ := if r.card = c.card then
    ((∏ i ∈ r, row i) * (∏ j ∈ c, col j) *
      vand (fun i => u i ^ 2) r * vand (fun j => v j ^ 2) c /
      (∏ i ∈ r, ∏ j ∈ c, (u i ^ 2 - v j ^ 2))) ^ 2 else 0
  let term (q : ℝ) (s : Finset ℕ × Finset ℕ) : ℝ :=
    (weight s.1 s.2 : ℝ) * q^(2*(s.1.card + s.1.sum id + s.2.sum id))
'''
s=s[:s.index('/-- Successive')]+'''/-- Half-integer gamma normalization of the original matrix. Here w is the
central binomial coefficient divided by the corresponding power of four. -/
def H1 : Prop :=
'''+defs+mat+'  ∀ M q, X M q = A M q\n\n'+'''/-- The finite Gram expansion including every squared Cauchy minor. -/
def H2 : Prop :=
'''+defs+mat+wf+'''  ∀ (M : ℕ) (q : ℝ), (1 + (A M q)ᵀ * A M q).det =
    ∑ s ∈ (Finset.range M).powerset ×ˢ (Finset.range M).powerset, term q s

/-- The scalar Euler product evaluation. The summands involve only rational
numbers and nonnegative integer powers of the nome. -/
def H3 : Prop :=
'''+defs+wf+'''  ∀ q : ℝ, 0 < q → q < 1 →
    HasSum (term q) ((∏' k : ℕ, (1 - q^(2*(k+1)))) ^ (-(1/4 : ℝ)))

'''+s[s.index('private theorem box_exhausts'):]
s=s.replace('Tendsto box atTop atTop','Tendsto (fun M : ℕ => (Finset.range M).powerset ×ˢ (Finset.range M).powerset) atTop atTop').replace('  unfold H1 at h1\n  unfold H2 at h2','  dsimp only [H1] at h1\n  dsimp only [H2] at h2')
p.write_text(s)
q=Path('proofs/mo-325886.R1.H1.lean')
s=q.read_text() if not (d/'MO325886NamedStep.lean').exists() else (d/'MO325886NamedStep.lean').read_text()
(d/'MO325886NamedStep.lean').write_text(s)
orig=p0.read_text()
helper=orig[orig.index('def w :'):orig.index('def vandermondeProduct')]
helper=helper[helper.index('def u '):]
helper='''private def w (n : ℕ) : ℚ := ∏ k ∈ Finset.range n, (2*(k : ℚ)+1)/(2*(k+1))

private theorem w_succ (n : ℕ) : w (n+1) = w n * ((2*(n : ℚ)+1)/(2*(n+1))) :=
  Finset.prod_range_succ _ _
\n'''+helper.replace('def ','private def ')
s=s.replace('private theorem half_gamma',helper+'private theorem half_gamma').replace('(by positivity), w]', '(by positivity), w_succ]').replace('theorem OMA.solution : H1 := by\n  intro M q','theorem OMA.solution : OMA.R_mo_325886_R1.H1 := by\n  change ∀ M q, X M q = rationalMatrix M q\n  intro M q')
q.write_text(s)
