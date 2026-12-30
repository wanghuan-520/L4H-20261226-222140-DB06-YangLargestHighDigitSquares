from fractions import Fraction as F
from chain import Q, Z, bounds, chain

PAIRS = [(1,0),(0,1),(2,0),(1,1),(3,0),(0,2),(2,1),
         (1,2),(3,1),(0,3),(2,2),(1,3),(3,2),(2,3)]

def witness(n, intervals):
    assert n >= 4
    k = n-4
    r,p,z = 1,123,0
    for _ in range(k):
        c = 38*r-F(p*p,400*r)-z
        assert F(78,1000) <= c <= F(468,1000)
        d,e = next((d,e) for d,e in PAIRS
                   if F(78,1000) <= 10*c-F(20*p*d+d*d,4000*r)-e <= F(468,1000))
        r,p,z = 10*r,10*p+d,10*z+e
    c = 38*r-F(p*p,400*r)-z
    assert F(78,1000) <= c <= F(468,1000)
    q,E = next((q,e) for q,e in intervals if bounds(q,e)[0]<100*c<=bounds(q,e)[1])
    Z1 = 100*z+E
    a = 500*p+q
    t = 10**n
    x = 10*t*t-a
    m = a*a//(t*t)
    B = 20*a-m-1
    hi,lo = divmod(x*x,t*t)
    digits = str(lo).zfill(2*n)
    assert len(str(x))==2*n+1 and len(str(hi))==2*n+2
    assert m == 37 and x > 10*(t*t-(5*t+1)//3)+6
    assert a*a//10**(n+2)==38*10**(n-2)-1-Z1
    assert (p,20*q-38)==divmod(B,10000)
    assert (a*a)%100 in (69,89)
    assert set(str(hi)+digits[:n-2]+digits[-2:])<=set('6789')
    bad = next((i+1 for i,d in enumerate(digits) if d<'6'),None)
    print(f'n={n}, K={n-2}, L=2, q={q}, E={E:02}, tail={digits[-2:]}, first failing lower digit={bad}')
    if n<=6:
        print(f'x={x}, square blocks={hi}|{digits}')

if __name__=='__main__':
    intervals=chain()
    for n in [4,5,6,41,202]:
        witness(n,intervals)
