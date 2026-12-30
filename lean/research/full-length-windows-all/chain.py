from fractions import Fraction as F
from itertools import product

Q = (13,17,63,67,113,117,163,167)
Z = tuple(10*d+e for d,e in product(range(4),repeat=2))

def bounds(q,e):
    return (F(370*q,3000)+F(q*q,10**6)+e, F(123*q,1000)+e+1)

def chain():
    rows = [(bounds(q,e),q,e) for q,e in product(Q,Z)]
    lo, hi = F(78,10), F(468,10)
    x, chosen = lo, []
    while x < hi:
        eligible = [v for v in rows if v[0][0] < x < v[0][1]]
        assert eligible, x
        # Pick the eligible interval that reaches farthest to the right.
        row = max(eligible,key=lambda v:v[0][1])
        chosen.append(row[1:])
        x=row[0][1]
    assert bounds(*chosen[0])[0]<lo and hi<=bounds(*chosen[-1])[1]
    print(len(chosen), ','.join(f'({q},{e})' for q,e in chosen))
    print(f'endpoints {bounds(*chosen[0])[0]} < {lo} .. {hi} <= {bounds(*chosen[-1])[1]}')
    assert all(bounds(*b)[0] <= bounds(*a)[1] for a,b in zip(chosen,chosen[1:]))
    max_gap = max(bounds(*b)[0]-bounds(*a)[1] for a,b in zip(chosen,chosen[1:]))
    print(f'max signed gap {max_gap}')
    return tuple(chosen)

if __name__=='__main__':
    chain()
