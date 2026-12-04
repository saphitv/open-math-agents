from itertools import product
suffix='71916423724391817'
def propagate(s,steps=20):
 d=[{int(x)} for x in s]+[set(range(10)) for _ in range(steps)]
 out=[]
 def has(i,v):return i<0 or i>=len(d) or v in d[i]
 def force(i,v,why):
  if 0<=i<len(d) and d[i]!={v}:
   assert v in d[i]
   out.append((i,v,'fixed',why))
   d[i]={v}
   return 1
  return 0
 while True:
  changed=0
  for i,w in enumerate(d):
   for v in sorted(w):
    conflict=next((j for j in range(max(0,i-v),min(len(d),i+v+1)) if j!=i and d[j]=={v}),None)
    l,r=i-v-1,i+v+1
    if conflict is not None or (not has(l,v) and not has(r,v)):
     out.append((i,v,'excluded',('near',conflict) if conflict is not None else ('neither',l,r)))
     w.remove(v);changed+=1
     if not w:return out
   if len(w)==1:
    v=next(iter(w)); l,r=i-v-1,i+v+1
    if not has(l,v): changed+=force(r,v,('right',i,l))
    if not has(r,v): changed+=force(l,v,('left',i,r))
  if not changed: return None
if __name__=='__main__':
 for x in ['456','635']:
  trace=propagate(suffix+x);print(x,len(trace) if trace else None)
  if trace:
   print([s for s in trace if s[2]=='fixed'],trace[-4:])
