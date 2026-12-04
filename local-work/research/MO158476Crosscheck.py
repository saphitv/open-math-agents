from math import isqrt, prod
from collections import Counter
import subprocess, re
from pathlib import Path
d=Path('.oma/work')
primes=[p for p in range(17,250001,2) if p!=239 and all(p%r for r in range(3,isqrt(p)+1,2))]
exceptions=[int(l.split()[1]) for l in (d/'MO158476Range20.log').read_text().splitlines() if l.startswith('Residue')]
orders=[(p*p+1)//2 for p in primes+exceptions]
lines=subprocess.check_output(['factor'],input='\n'.join(map(str,orders)),text=True).splitlines()
assert len(lines)==len(orders)
def test(order,line):
 lhs,rhs=line.split(':'); assert int(lhs)==order
 fac=Counter(map(int,rhs.split())); assert prod(r**a for r,a in fac.items())==order
 isolated=ordinary=False
 for q,e in fac.items():
  if e>2: continue
  others=[(r,a) for r,a in fac.items() if r!=q]
  divisors=[1]
  for r,a in others: divisors=[v*r**j for v in divisors for j in range(a+1)]
  ordinary |= all(v==1 or (v-1)%q for v in divisors)
  isolated |= all(len({pow(r,j,q) for j in range(a+1)})==a+1 and len({pow(q,j,r) for j in range(e+1)})==e+1 for r,a in others)
 return bool(ordinary),bool(isolated)
pair=[test(n,l) for n,l in zip(orders,lines,strict=True)]
assert pair[len(primes):]==[(False,True)]*len(exceptions)
small=pair[:len(primes)]
counts=[len(small),sum(a for a,b in small),sum(a and b for a,b in small),sum(not a and b for a,b in small),sum(not a and not b for a,b in small)]
assert counts==list(map(int,re.findall(r'\d+', (d/'MO158476RangeSmall.log').read_text().splitlines()[-1])))
print('GNU factor and independent divisor enumeration agree up to 250,000 and for the twelve exceptional orders.',counts)
