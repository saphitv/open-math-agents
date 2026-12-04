import sympy as s
from pathlib import Path
z,b,x=s.symbols("z b x")
def split(label,out_factors,numerator):
 O=s.prod(out_factors)
 m=s.degree(O,z)
 I=s.factor(O.subs(z,1/z)*z**m)
 ls=[s.Poly(z**j*I-z**(m-1-j)*O,z) for j in range(m)]
 M=s.Matrix([[p.nth(i) for p in ls] for i in range(m)])
 rhs=s.Matrix([s.Poly(numerator,z).nth(i) for i in range(m)])
 from sympy.polys.matrices import DomainMatrix
 mat,vec=M.to_DM().unify(rhs.to_DM()); v,d=mat.solve_den(vec)
 coeff=[s.factor(e/mat.domain.to_sympy(d)) for e in v.to_Matrix()]
 common=s.factor(s.lcm([s.denom(e) for e in coeff]))
 ps=[s.factor(s.cancel(c*common)) for c in coeff]
 print(label,'D',common,'degrees', [len(s.expand(v).as_ordered_terms()) for v in ps],flush=True)
 print('P0',ps[0],flush=True)
 assert s.expand(sum(ps[j]*(z**j*I-z**(m-1-j)*O) for j in range(m))-numerator*common)==0
 import pickle
 Path('mo330905-'+label+'.pkl').write_bytes(pickle.dumps((out_factors,I,numerator,common,ps)))
 return s.factor(-ps[0]/(common*O.subs(z,0)))
f1=split('inner',[1-b*x*z,b-x*z,(1-x*z)**2],z**3*(1-z))
k=b**3*(1-b)/((1-b*x)**2*(b-x)**2)
assert s.cancel(k*f1-s.sympify(Path('mo330905-inner.txt').read_text()))==0
S=z**2*x**3+z*x**6+z*x**4+2*z*x**3+z*x**2+z+x**3
f2=split('outer',[(1-z*x)**2,1+z*x,(1-z*x**2)**2],z**3*(z-1)*S)
print('outer normalized',s.factor(f2/((x-1)*(x+1)**3)),flush=True)
assert s.cancel(f2/((x-1)*(x+1)**3)-s.sympify(Path('mo330905-outer.txt').read_text()))==0
