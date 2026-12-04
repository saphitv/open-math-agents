from collections import Counter, defaultdict
from itertools import combinations, permutations
from functools import lru_cache
from math import factorial

def counts(n):
 edges=list(combinations(range(n),2));index={p:i for i,p in enumerate(edges)}
 masks={0}
 # Form a partition by adjoining a point to a block of a partition of the rest.
 partitions=[()]
 for x in range(n):
  partitions=[q for p in partitions for q in [p+((x,),)]+[p[:j]+(p[j]+(x,),)+p[j+1:] for j in range(len(p))]]
 masks={sum(1<<index[q] for b in p for q in combinations(b,2)) for p in partitions}-{0}
 reps={};sizes=Counter()
 for p in permutations(range(n)):
  seen=set();cycles=[]
  for i in range(n):
   if i in seen:continue
   j=i;k=0
   while j not in seen:seen.add(j);j=p[j];k+=1
   cycles.append(k)
  shape=tuple(sorted(cycles));reps[shape]=p;sizes[shape]+=1
 weighted=0;certificate=[]
 for shape,p in sorted(reps.items()):
  em=[index[tuple(sorted((p[x],p[y])))] for x,y in edges]
  move=lambda r:sum(1<<em[i] for i in range(len(edges)) if r&(1<<i))
  rows=list(masks);visited=set();candidates=defaultdict(list)
  for r in rows:
   if r in visited:continue
   mask=0;q=r;good=True
   while q not in visited:
    visited.add(q);good &= not bool(q&mask);mask |= q;q=move(q)
   if good:
    for i in range(len(edges)):
     if mask>>i&1: candidates[i].append(mask)
  @lru_cache(None)
  def fixed(u):
   if not u:return 1
   pivot=(u&-u).bit_length()-1
   return sum(fixed(u^q) for q in candidates[pivot] if q&u==q)
  f=fixed((1<<len(edges))-1);weighted+=sizes[shape]*f;certificate.append((shape,sizes[shape],f))
 assert weighted%factorial(n)==0
 return (2*weighted//factorial(n),certificate)
for n in range(7):
 c,details=counts(n);print(n,c,details,flush=True)
