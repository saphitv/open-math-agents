from math import isqrt
from pathlib import Path

def prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % i for i in range(3, isqrt(n)+1, 2))

def term(p):
    q = p//2
    return (prime(p) and p==2*q+1 and q%4==3 and all(q%(i*i) for i in range(2,isqrt(q)+1))
            and isqrt(4*p-q)**2 != 4*p-q and isqrt(q+1)**2 != q+1)

def bank(left,right,indices):
    es=list(range(left,right+1,2))
    remain=(1<<len(es))-1
    if left==48:
        for e in (104,128): remain ^= 1<<((e-left)//2)
    terms=[p for p in indices if term(p)]
    maxd=max(max(abs(p-left),abs(p-right)) for p in terms)
    primes={v for v in range(3,maxd+1,2) if prime(v)}|{1,2}
    masks={p:sum(1<<k for k,e in enumerate(es) if abs(p-e)<=e and abs(p-e) in primes) for p in terms}
    chosen=[]
    while remain:
        p=max(terms,key=lambda t:(remain&masks[t]).bit_count())
        assert remain&masks[p]
        remain &= ~masks[p]
        chosen.append(p)
    return chosen

work=Path('.oma/work')
for tag,lo,hi,ps in [('early',48,5000,range(47,3900,8)),
                     ('later',1488696,1500000,range(1487007,1501120,8))]:
    selected=bank(lo,hi,ps)
    (work/f'a240583-bank-{tag}.txt').write_text(str(selected))
    print(tag,len(selected),selected)
