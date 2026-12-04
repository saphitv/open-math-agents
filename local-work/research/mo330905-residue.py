import sympy as s
from pathlib import Path

a,b,x,t = s.symbols('a b x t')
num = a**3*b**3*(1-a)*(1-b)
factors = [(1-a*b*x,1),(b-a*x,1),(a-b*x,1),(a*b-x,1),(1-a*x,2),(a-x,2),(1-b*x,2),(b-x,2)]
def prod(fs): return s.prod(f**m for f,m in fs)
def at(expr,v,r): return s.factor(expr.subs(v,r))
def atpole(v,r,num,fs,index):
    f,m=fs[index]
    pieces=fs[:index]+fs[index+1:]
    smooth=at(num,v,r)/(at(f.diff(v),v,r)**m*prod([(at(g,v,r),j) for g,j in pieces]))
    if m==1: return s.factor(smooth)
    if m==2:
        logd=at(num.diff(v),v,r)/at(num,v,r)-sum(j*at(g.diff(v),v,r)/at(g,v,r) for g,j in pieces)
        return s.factor(smooth*logd)
    raise RuntimeError((v,r,m))
inner_parts=[atpole(a,r,num,factors,i) for r,i in [(b*x,2),(x/b,3),(x,5)]]
inner=s.factor(s.together(sum(inner_parts)))
print("inner",s.factor(s.denom(inner)),flush=True)
Path('mo330905-inner.txt').write_text(str(inner))
N,D=inner.as_numer_denom()
print("numerator degree",s.degree(N,b),s.degree(N,x),"terms",len(N.expand().as_ordered_terms()),flush=True)
print("denominator factors",s.factor_list(D,b),flush=True)
unit,fs=s.factor_list(D,b)
outer_parts=[atpole(b,r,N/unit,fs,next(i for i,(f,m) in enumerate(fs) if s.simplify(f.subs(b,r))==0)) for r in [-x,x,x**2]]
outer=s.factor(s.together(sum(outer_parts)))
print('inner numerator',s.factor(N),flush=True)
print('outer terms',outer_parts,flush=True)
print('answer',outer,flush=True)
Path('mo330905-outer.txt').write_text(str(outer))
