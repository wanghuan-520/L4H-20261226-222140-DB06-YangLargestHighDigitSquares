from fractions import Fraction as F

low, high = F(68, 1000), F(467, 1000)
order = [(1,0),(0,1),(2,0),(1,1),(3,0),(0,2),(2,1),
         (1,2),(3,1),(0,3),(2,2),(1,3),(3,2),(2,3)]

def build(k, l, report=True):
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
    n = k+l+1
    t, R = 10**n, 10**l
    c = 37*r - F(p*p, 400*r) - z
    assert low <= c <= high and l >= 2
    u = F(10*R+20, 30*R)
    p0, z0 = p, z
    if k and p % 10:
        p -= 1
        mode = "decrement-p"
    else:
        assert k == 0 or z % 10
        if 37*r - (p+u)**2/(400*r) - z <= 0:
            z -= 1
            mode = "decrement-z"
        else:
            mode = "unchanged"
    assert 0 < 37*r - (p+u)**2/(400*r) - z <= 1
    assert set(str(p)+str(z)) <= set("0123")
    a = p*R//2 + (R+2)//6
    x = 10*t*t-a
    m, rem = divmod(a*a, t*t)
    b = 20*a-m-1
    assert x > 10*(t*t-(5*t+1)//3)+6 and t*t <= x < 10*t*t
    assert m == 36
    assert divmod(b, R) == (10*p+3, (R-1)//3-30)
    assert set(str(b)) <= set("0123")
    assert a*a//10**(2*n-k) == 37*r-1-z
    assert a*a%R == (8*R+1)//9
    assert x*x%t**2 == rem
    digits = str(rem).zfill(2*n)
    assert set(digits[:k]+digits[-l:]) <= set("6789")
    bad = next((i+1 for i,digit in enumerate(digits) if digit < "6"), None)
    row = (k,l,n,mode,p0%10,z0%10,bad)
    if report:
        print("K=%d L=%d n=%d adjustment=%s d=%d e=%d first bad=%s" % row)
    return mode

for args in [(0,2),(0,3),(1,2),(2,3),(9,3),(20,20),(100,100),(200,2)]:
    build(*args)
modes = {}
for k in range(1,301):
    mode = build(k,3,False)
    if mode not in modes:
        modes[mode] = k
        build(k,3)
assert set(modes) == {"decrement-p", "decrement-z", "unchanged"}
