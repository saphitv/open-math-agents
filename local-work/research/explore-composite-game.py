import subprocess, functools, collections
from functools import lru_cache
@lru_cache(None)
def fac(n):
    line=subprocess.check_output(['factor',str(n)],text=True)
    return tuple(map(int,line.split(':')[1].split()))
@lru_cache(None)
def step(n):
    k=len(set(fac(n)))
    if k<2: return 0
    j=n+1
    while len(set(fac(j)))!=k: j+=1
    return n+j
if __name__=='__main__':
    import sys
    items=[]
    for n in range(2,201):
        v=n
        for i in range(71):
            if i==70 or step(v)==0: break
            v=step(v)
        if i>=25: print(n,i,v,flush=True)
        items.append((i,n,v))
    print('longest',sorted(items,reverse=True)[:10])
