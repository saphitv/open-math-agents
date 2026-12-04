from fractions import Fraction as Q
from math import comb,prod
from itertools import combinations
def u(i):return Q(4*i+1,4)
def v(j):return Q(4*j+3,4)
def w(i):return Q(comb(2*i,i),4**i)
def a(i):return w(i)*u(i)
def b(j):return (2*j+1)*w(j)
def den(i,j):return u(i)**2-v(j)**2
def minor_weight(r,c):
 row=prod(a(i) for i in r)
 col=prod(b(j) for j in c)
 vr=prod(u(j)**2-u(i)**2 for i,j in combinations(r,2))
 vc=prod(v(j)**2-v(i)**2 for i,j in combinations(c,2))
 return (Q(row*col*vr*vc)/prod(den(i,j) for i in r for j in c))**2
def det(t):
 t=[r.copy() for r in t]
 result=Q(1)
 for i in range(len(t)):
  p=t[i][i];result*=p
  for j in range(i+1,len(t)):
   scale=t[j][i]/p
   for k in range(i+1,len(t)):t[j][k]-=scale*t[i][k]
 return result
for m in range(7):
 for q in [Q(-2,3),Q(0),Q(1,2),Q(4,3)]:
  X=[[a(i)*b(j)*q**(i+j+1)/den(i,j) for j in range(m)] for i in range(m)]
  gram=[[(i==j)+sum(X[t][i]*X[t][j] for t in range(m)) for j in range(m)] for i in range(m)]
  rhs=sum(minor_weight(r,c)*q**(2*(k+sum(r)+sum(c))) for k in range(m+1)
          for r in combinations(range(m),k) for c in combinations(range(m),k))
  assert det(gram)==rhs,(m,q)
print('Exact rational Gram/minor comparison passed in 28 cases (sizes 0 to 6).')
