from pathlib import Path
from runpy import run_path
d=Path('.oma/work')
build=run_path(str(d/'MO158476Build.py'))
original={x[0]:x[1] for x in build['cases']}
src=(d/'MO158476Checked.lean').read_text()
text=[]
primes=[]
audit=[]
for row in (d/'MO158476Range20.log').read_text().splitlines():
 if not row.startswith('Residue '): continue
 _,p,q,e,*factors=row.split()
 p,q,e=map(int,(p,q,e)); primes.append(p)
 f=[tuple(map(int,z.split('^'))) for z in factors]
 if original.get(p)==q: continue
 name='central_'+str(p)
 proof=build['body'](p,q,e,f)
 if p in original:
  proof=proof.replace(name,name+'_also');name+='_also'
 text.append(proof);audit.append(name)
text.append('theorem exception_primes : '+' ∧ '.join(f'Nat.Prime {p}' for p in primes)+' := by\n  norm_num\n')
audit.append('exception_primes')
i=src.index('#print axioms')
src=src[:i]+'\n'.join(text)+'\n'+'\n'.join('#print axioms '+name for name in audit)+'\n'+src[i:]
(d/'MO158476RangeChecked.lean').write_text(src)
