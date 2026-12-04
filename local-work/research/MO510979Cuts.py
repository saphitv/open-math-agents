from functools import lru_cache
from time import monotonic
def search(n,limit=1):
 started=monotonic();nodes=0;best=0
 def dfs(order,seen,history):
  nonlocal nodes,best
  nodes+=1
  best=max(best,len(history))
  if len(history)==n//2:return history
  if monotonic()-started>limit:return
  for l in sorted(range(1,n),key=lambda i:abs((n-1)/2-i)):
   q=order[:];v=seen[:]
   for t in range(n):
    p,r=q[0],q[l];u=1<<((t+l)%n);z=1<<t
    if v[p]&u or v[r]&z:break
    v[p]|=u;v[r]|=z
    q=q[1:l]+[q[0]]+q[l+1:]+[q[l]]
   else:
    res=dfs(q,v,history+[l])
    if res:return res
 ret=dfs(list(range(n)),[1<<i for i in range(n)],[])
 print(n,ret,'best',best,'nodes',nodes,flush=True)
for n in [5,7,9,11,13,15,17,19,21,23,25,27]:search(n)
