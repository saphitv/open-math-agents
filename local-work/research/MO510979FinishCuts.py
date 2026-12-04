from pathlib import Path
from itertools import combinations
from time import monotonic
import random,sys,json
def search(n,secs):
 rng=random.Random(9953+n); deadline=monotonic()+secs;nodes=0;best=0
 edges=list(combinations(range(n),2));full=(1<<n)-1
 def finish(order,seen,hist,budget):
  nonlocal nodes,best
  memo=set()
  def advance(pos,vis,left):
   nonlocal nodes,best
   best=max(best,n*(n-1)//2-left);nodes+=1
   if left==0:return []
   if len(memo)>=budget or monotonic()>=deadline:return
   key=(tuple(pos),tuple(vis))
   if key in memo:return
   memo.add(key)
   for i in range(n):
    if vis[i]==full and any(v&(1<<pos[i])==0 for v in vis):return
   choices=[]
   for x,y in edges:
    a,b=pos[x],pos[y]
    if vis[x]&(1<<b) or vis[y]&(1<<a):continue
    choices.append((x,y))
   rng.shuffle(choices)
   for x,y in choices:
    a,b=pos[x],pos[y];old=(vis[x],vis[y])
    pos[x],pos[y]=b,a;vis[x]|=1<<b;vis[y]|=1<<a
    ans=advance(pos,vis,left-1)
    pos[x],pos[y]=a,b;vis[x],vis[y]=old
    if ans is not None:return [(x,y)]+ans
  pos=[0]*n
  for t,p in enumerate(order):pos[p]=t
  extra=advance(pos,seen[:],n*(n-1)//2-len(hist))
  if extra is not None:return hist+extra
 def dfs(order,seen,hist):
  if monotonic()>=deadline:return
  if len(hist)>=n*(n//2-2):
   ans=finish(order,seen,hist,6000 if len(hist)<n*(n//2-1) else 20000)
   if ans:return ans
  if len(hist)>=n*(n//2-1):return
  cuts=list(range(1,n));rng.shuffle(cuts)
  for l in cuts:
   q=order[:];v=seen[:];steps=[]
   for t in range(n):
    x,y=q[0],q[l];u=1<<((t+l)%n);z=1<<t
    if v[x]&u or v[y]&z:break
    v[x]|=u;v[y]|=z;steps.append((x,y))
    q=q[1:l]+[x]+q[l+1:]+[y]
   else:
    ans=dfs(q,v,hist+steps)
    if ans:return ans
 r=dfs(list(range(n)),[1<<i for i in range(n)],[])
 if r:
  pos=list(range(n));seen=[{i} for i in range(n)]
  for a,b in r:
   pos[a],pos[b]=pos[b],pos[a];seen[a].add(pos[a]);seen[b].add(pos[b])
  assert all(len(v)==n for v in seen) and len(r)==n*(n-1)//2
  Path(f'.oma/work/MO510979Witness{n}.json').write_text(json.dumps(r))
 print(n,'solved',bool(r),'best',best,'nodes',nodes,flush=True)
for s in sys.argv[1:]:
 n,t=map(int,s.split('/'));search(n,t)
