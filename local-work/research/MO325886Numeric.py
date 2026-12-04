from math import exp,log1p,pi,lgamma,prod
def matrix(q,N):
 return [[2/pi*exp(lgamma(m-.5)+lgamma(n+.5)-lgamma(m)-lgamma(n))*(m-.75)/((m-.75)**2-(n-.25)**2)*q**(m+n-1) for n in range(1,N+1)] for m in range(1,N+1)]
def det(a):
 a=[row.copy() for row in a]; d=1
 for i in range(len(a)):
  j=max(range(i,len(a)),key=lambda j:abs(a[j][i]))
  if i!=j:a[i],a[j]=a[j],a[i];d=-d
  p=a[i][i];d*=p
  for j in range(i+1,len(a)):
   f=a[j][i]/p
   for k in range(i+1,len(a)):a[j][k]-=f*a[i][k]
 return d
N=64
for q in (.2,.5,.75):
 x=matrix(q,N)
 actual=[det([[(i==j)+sum(x[t][i]*x[t][j] for t in range(N)) for j in range(N)] for i in range(N)])]
 for sign in (1,-1):
  actual.append(det([[(i==j)+sign*x[i][j] for j in range(N)] for i in range(N)]))
 actual.append(det([[(i==j)-sum(x[i][t]*x[t][j] for t in range(N)) for j in range(N)] for i in range(N)]))
 target=[exp(sum(-log1p(-q**(2*k))/4 for k in range(1,257)))]
 for sign in (1,-1):
  target.append(exp(sum(log1p(-sign*q**(2*k-1))/2-log1p(-q**(2*k))/8 for k in range(1,257))))
 target.append(exp(sum(log1p(-q**(4*k-2))/2-log1p(-q**(2*k))/4 for k in range(1,257))))
 alt=exp(sum(-(-1)**k*log1p(-q**(2*k))/4 for k in range(1,257)))
 err=max([abs(a-b) for a,b in zip(actual,target)]+[abs(alt-target[-1])])
 print('q',q,'max absolute difference',err)
 assert err<1e-8
