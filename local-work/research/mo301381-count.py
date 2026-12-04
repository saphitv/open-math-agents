from itertools import combinations,permutations
from functools import lru_cache
def census(n):
 edges=list(combinations(range(n),2)); index={p:i for i,p in enumerate(edges)}; full=(1<<len(edges))-1
 def codes(labels,k):
  if len(labels)==n:
   yield sum(1<<i for i,(x,y) in enumerate(edges) if labels[x]==labels[y]);return
  for j in range(k+1):yield from codes(labels+[j],max(k,j+1))
 masks=list(codes([],0)); opts=[[r for r in masks if r>>i&1] for i in range(len(edges))]
 moves=[[index[tuple(sorted((p[x],p[y])))] for x,y in edges] for p in permutations(range(n))]
 tables=[{r:sum(1<<mov[i] for i in range(len(edges)) if r>>i&1) for r in masks} for mov in moves]
 seen=set();orbits=0;solutions=0
 def walk(rem,selection):
  nonlocal orbits,solutions
  if not rem:
   solutions+=1
   s=tuple(sorted(selection))
   if s not in seen:
    orbits+=1
    seen.update(tuple(sorted(t[r] for r in s)) for t in tables)
   return
  i=(rem&-rem).bit_length()-1
  for r in opts[i]:
   if r&rem==r: walk(rem^r,selection+[r])
 walk(full,[])
 assert len(seen)==solutions and len(masks)==len(set(masks))
 return n,len(masks),solutions,orbits,2*orbits
for n in range(0,7): print(*census(n),flush=True)
