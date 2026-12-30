from fractions import Fraction

PAIRS = [(1,0),(0,1),(2,0),(1,1),(3,0),(0,2),(2,1),
         (1,2),(3,1),(0,3),(2,2),(1,3),(3,2),(2,3)]

def witness(k, l, terminal=None):
    assert k >= 1 and l >= 3
    r, R = 1, 10**l
    if l == 3:
        p, m = 123, 37
        lo, hi = Fraction(78, 1000), Fraction(468, 1000)
        candidates = (63, 167)
    else:
        p, m = 121, 36
        lo, hi = Fraction(68, 1000), Fraction(467, 1000)
        candidates = ((R+20)//60, (R+2)//6)
    z = 0
    for _ in range(k-1):
        c = (m+1)*r-Fraction(p*p,400*r)-z
        assert lo <= c <= hi
        d, e = next((d,e) for d,e in PAIRS
                    if lo <= 10*c-Fraction(20*p*d+d*d,4000*r)-e <= hi)
        r, p, z = 10*r, 10*p+d, 10*z+e
    t, n = 10*r*R, k+l
    for q in candidates if terminal is None else (candidates[terminal],):
        a = p*R//2+q
        square_prefix = a*a//(10*r*R*R)
        e = (m+1)*10*r-1-10*z-square_prefix
        if 0 <= e <= 3:
            break
    else:
        raise AssertionError((k,l,terminal))
    x = 10*t*t-a
    upper, low = divmod(x*x,t*t)
    square_low = str(low).zfill(2*n)
    assert a*a//(t*t) == m
    assert t*t <= x < 10*t*t and x > 10*(t*t-(5*t+1)//3)+6
    assert set(str(upper)+square_low[:k]+square_low[-l:]) <= set("6789")
    assert len(str(upper)) == 2*n+2
    print(f"K={k}, L={l}, n={n}, m={m}, q={q}, e={e}, upper={upper if n<=6 else 'checked'}, "
          f"head={square_low[:k] if k<10 else 'checked'}, tail={square_low[-l:] if l<10 else 'checked'}")

witness(2,3)
witness(1,4)
witness(1,4,0)
witness(1,4,1)
witness(100,100)
