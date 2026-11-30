"""Recompute the two-test coverage with GNU factor and explicit divisor lists."""
from collections import Counter
from math import isqrt,prod
from pathlib import Path
import subprocess
d=Path(__file__).resolve().parent
bound=20_000_000
flags=bytearray(b'\x01')*(bound+1)
for k in range(2,isqrt(bound)+1):
 if flags[k]:
  flags[k*k::k]=b'\0'*((bound-k*k)//k+1)
expected={int(l.split()[1]) for l in (d/'mo-158476-range.txt').read_text().splitlines() if l.startswith('Residue ')}
def test(block):
 orders=[(p*p+1)//2 for p in block]
 lines=subprocess.check_output(['factor'],input='\n'.join(map(str,orders)),text=True).splitlines()
 count=0
 for p,n,line in zip(block,orders,lines,strict=True):
  lhs,rhs=line.split(':')
  factors=Counter(map(int,rhs.split()))
  assert int(lhs)==n and prod(r**a for r,a in factors.items())==n
  eligible=[q for q,e in reversed(factors.items()) if e<=2]
  def unique(q):
   # Every possible Sylow count divides the prime-to-q part.
   divisors=[1]
   for r,e in factors.items():
    if r!=q: divisors=[x*r**j for x in divisors for j in range(e+1)]
   return all(x%q!=1 for x in divisors if x!=1)
  if any(unique(q) for q in eligible):
   assert p not in expected
   continue
  assert p in expected
  def distinct(r,a,q): return len({pow(r,j,q) for j in range(a+1)})==a+1
  assert any(all(distinct(r,a,q) and distinct(q,factors[q],r) for r,a in factors.items() if r!=q) for q in eligible)
  count+=1
 return count
block=[]; total=0; exceptional=0
for p in range(17,bound+1,2):
 if p!=239 and flags[p]:
  block.append(p); total+=1
 if len(block)==10000:
  exceptional+=test(block); block=[]
if block: exceptional+=test(block)
assert total==1270600 and exceptional==len(expected)==12
print(f'Independent GNU factor verification passed for all {total} primes, including {exceptional} residue-only cases.')
