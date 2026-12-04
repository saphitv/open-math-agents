from fractions import Fraction as Q
from functools import lru_cache
from math import comb,prod
@lru_cache(None)
def row(i):return Q(comb(2*i,i),4**i)*Q(4*i+1,4)
@lru_cache(None)
def col(j):return Q(comb(2*j,j),4**j)*(2*j+1)
@lru_cache(None)
def u2(i):return Q((4*i+1)**2,16)
@lru_cache(None)
def v2(i):return Q((4*i+3)**2,16)
@lru_cache(None)
def part(t,isrow):
 f=u2 if isrow else v2
 return prod((row if isrow else col)(i) for i in t)*prod(f(j)-f(i) for k,i in enumerate(t) for j in t[k+1:])
def value(r,c):
 return (Q(part(r,True)*part(c,False))/prod(u2(i)-v2(j) for i in r for j in c))**2
@lru_cache(None)
def tuples(k,s,lo=0):
 if k==0:return [()] if s==0 else []
 return [(i,)+t for i in range(lo,(s-k*(k-1)//2)//k+1) for t in tuples(k-1,s-i,i+1)]
N=28
h=[Q(0)]*(N+1)
p=[Q(1)]
for n in range(N+1):
 for k in range(n+1):
  if k*k>n: break
  for t in range(n-k+1):
   for r in tuples(k,t):
    for c in tuples(k,n-k-t):
     h[n]+=value(r,c)
 if n:
  p.append(sum(sum(d for d in range(1,j+1) if j%d==0)*p[n-j] for j in range(1,n+1))/(4*n))
 assert p[n]==h[n],(n,p[n],h[n])
print('Exact agreement for every degree 0 through',N,'in t=q².')
print('Degrees 0 through 6:',', '.join(str(x) for x in h[:7]))
