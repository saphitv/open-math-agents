import sympy as s, pickle
from pathlib import Path
def ln(x): return str(x).replace('**','^')
lines=['noncomputable section','private def mid (b x : ℂ) := b^2*x^3 + b*x^6 + b*x^4 + 2*b*x^3 + b*x^2 + b + x^3']
for label,pre in [('inner','i'),('outer','e')]:
 _,_,_,_,ps=pickle.loads(Path('mo330905-'+label+'.pkl').read_bytes())
 vs='b x' if pre=='i' else 'x'
 for j,c in enumerate(ps):
  val='b * mid b x' if pre=='i' and j==0 else ln(c)
  lines.append(f'private def {pre}C{j} ({vs} : ℂ) : ℂ := {val}')
 m=len(ps)
 for suf,order in [('P',range(m)),('V',reversed(range(m)))]:
  v=' + '.join(f'{pre}C{c} {vs} * z^{j}' for j,c in enumerate(order))
  lines.append(f'private def {pre}{suf} ({vs} z : ℂ) := {v}')
lines+=['private def iO (b x z : ℂ) := (1-b*(x*z))*(b-x*z)*(1-x*z)^2',
'private def iI (b x z : ℂ) := (z-b*x)*(b*z-x)*(z-x)^2',
'private def iD (b x : ℂ) := (b-x^2)^2*(b+x)*(x-1)*(x+1)^3*(1+b*x)*(1-b*x^2)^2',
'private def iN (z : ℂ) := z^3*(1-z)',
'private def iK (b x : ℂ) := b^3*(1-b)/((1-b*x)^2*(b-x)^2)',
'private def eO (x z : ℂ) := (1-x*z)^2*(1+x*z)*(1-x^2*z)^2',
'private def eI (x z : ℂ) := (z-x)^2*(z+x)*(z-x^2)^2',
'private def eD (x : ℂ) := (x-1)^5*(x+1)^3*(x^2+1)^2*(x^2+x+1)^3',
'private def eN (x z : ℂ) := z^3*(z-1)*mid z x',
'private def eK (x : ℂ) := 1/((x-1)*(x+1)^3)']
for pre,vs,d in [('i','b x',4),('e','x',5)]:
 args=f'{vs} z'
 N='iN z' if pre=='i' else 'eN x z'
 defs=' '.join(f'{pre}C{j}' for j in range(d))
 lines+=['set_option maxHeartbeats 6000000 in',f'private theorem {pre}Identity ({args} : ℂ) :',
 f'    {N} * {pre}D {vs} = {pre}P {args} * {pre}I {args} - {pre}V {args} * {pre}O {args} := by',
 f'  unfold {pre}N {pre}D {pre}P {pre}I {pre}V {pre}O {defs} mid','  ring',
 f'private theorem {pre}InvO ({args} : ℂ) (hz : z ≠ 0) :',
 f'    {pre}I {args} = z^{d} * {pre}O {vs} z⁻¹ := by',
 f'  unfold {pre}I {pre}O','  field_simp','  ring',
 f'private theorem {pre}InvP ({args} : ℂ) (hz : z ≠ 0) :',
 f'    {pre}V {args} = z^{d-1} * {pre}P {vs} z⁻¹ := by',f'  unfold {pre}V {pre}P','  field_simp','  ring']
with open('MO330905Calc.lean','a') as f:f.write('\n'.join(lines)+'\n')
