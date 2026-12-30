from fractions import Fraction as F

low, high = F(68, 1000), F(467, 1000)
order = [(1,0),(0,1),(2,0),(1,1),(3,0),(0,2),(2,1),
         (1,2),(3,1),(0,3),(2,2),(1,3),(3,2),(2,3)]

def build(k, l, gap):
    p, z, r = 121, 0, 1
    for _ in range(k):
        c = 37*r - F(p*p,400*r) - z
        assert low <= c <= high
        shifts = [F(20*p*d + d*d, 4000*r) for d in range(4)]
        points = [shifts[d] + e for d, e in order]
        assert points[0] <= 9*low and points[-1] >= 9*high
        assert all(0 <= b-a <= high-low for a, b in zip(points, points[1:]))
        d, e = next((d, e) for d,e in order if low <= 10*c-shifts[d]-e <= high)
        p, z, r = 10*p+d, 10*z+e, 10*r
    n = k+l+gap
    t, R = 10**n, 10**l
    a = (10**gap*p//20)*R + (2*R+1)//3
    x = 10*t*t-a
    m, rem = divmod(a*a, t*t)
    b = 20*a-m-1
    assert x > 10*(t*t-(5*t+1)//3)+6 and t*t <= x < 10*t*t
    assert m == 36
    assert divmod(b, R) == (10**gap*p+13, (R-1)//3-30)
    assert set(str(b)) <= set("0123")
    assert a*a//10**(2*n-k) == 37*r-1-z
    assert a*a%R == (8*R+1)//9
    assert x*x%t**2 == rem
    digits = str(rem).zfill(2*n)
    assert set(digits[:k]+digits[-l:]) <= set("6789")
    bad = next((i+1 for i,digit in enumerate(digits) if digit < "6"), None)
    print(f"K={k}, L={l}, gap={gap}, n={n}, m={m}, first failing square-block digit={bad}")

for args in [(0,3,3),(1,3,3),(20,18,3),(21,19,3),(100,100,3),(200,17,7)]:
    build(*args)
