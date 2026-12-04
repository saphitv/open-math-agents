from math import gcd

def fiber(q):
    result = []
    depth = 0
    nodes = 0
    def visit(n, xs, score):
        nonlocal depth, nodes
        nodes += 1
        depth = max(depth, len(xs))
        if score > q: return
        if score == q: result.append(n)
        inc = sum(gcd(2*n, t) == 1 for t in xs)
        if score != q and inc == 0 and q < score + sum(n % t == 0 for t in xs): return
        visit(2*n, [2*n, *xs], score+inc)
        if n > 4 and n % 6 == 4:
            p = (n-1)//3
            visit(p, [p, *xs], score+sum(gcd(p,t)==1 for t in xs))
    visit(1, [], 0)
    return sorted(result), depth, nodes

if __name__ == '__main__':
    for q in range(11, 56, 2):
        xs, depth, nodes = fiber(q)
        print(q, depth, nodes, len(xs), xs if q <= 21 else xs[-2:])
