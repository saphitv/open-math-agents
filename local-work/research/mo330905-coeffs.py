from collections import Counter
from pathlib import Path
import sympy as s
limit = 32
weights = [(1,1),(1,-1),(-1,1),(-1,-1),(1,0),(1,0),(-1,0),(-1,0),(0,1),(0,1),(0,-1),(0,-1)]
levels = [Counter() for _ in range(limit+1)]
levels[0][0,0] = 1
for da, db in weights:
    for degree in range(1,limit+1):
        for (a,b),v in levels[degree-1].items():
            levels[degree][a+da,b+db] += v
coeffs = [row[0,0]-row[-1,0]-row[0,-1]+row[-1,-1] for row in levels]
x = s.symbols('x')
p,q = s.fraction(s.sympify(Path('mo330905-outer.txt').read_text()))
test = s.Poly(sum(c*x**i for i,c in enumerate(coeffs))*q-p,x)
assert all(test.nth(i)==0 for i in range(limit+1))
print('Exact Laurent constant terms match the proposed rational function through degree',limit)
print(coeffs[:13])
