Q = 516505555505155015655
U = 3 * Q + 2
B_PREFIX = 10330111110103100313113
S_PREFIX = 2667779888676887686997
C = 10 * S_PREFIX
D = 9 * 10**19

assert U**2 - C * D == 82718688691515899089
assert (C + 1) * D - U**2 == 7281311308484100911
assert 2 * U + 1 < ((C + 1) * D - U**2) * 426
assert 18 * 10**20 - U == 250483333484534953033

for n in (23, 24, 41, 42, 65):
    t = 10**n
    r = 10**(n - 20)
    a = Q * r + (2 * r + 1) // 3
    x = 10 * t**2 - a
    candidate = 10 * (t**2 - (5 * t + 1) // 3) + 6
    m, lower = divmod(a**2, t**2)
    b = 20 * a - m - 1
    assert m == 26 and 5 * t < a < 6 * t
    assert candidate < x and t**2 <= x < 10 * t**2
    assert divmod(b, r) == (B_PREFIX, (r - 1) // 3 - 20)
    assert set(str(b)) <= set("0123")
    assert a**2 % r == (8 * r + 1) // 9
    assert set(str(a**2 % r)) <= set("6789")
    assert a**2 // 10**(2 * n - 20) == S_PREFIX
    assert set(str(S_PREFIX)[2:]) <= set("6789")
    assert x**2 % t**2 == lower
    lower_digits = str(lower).zfill(2 * n)
    first_bad = next(i for i, digit in enumerate(lower_digits) if digit < "6")
    assert first_bad == 20 and lower_digits[first_bad] == "0"
    assert a**2 // 10**(2 * n - 21) == C
    print(f"n={n}, m={m}, B prefix={B_PREFIX}, square prefix={S_PREFIX}, "
          f"good tail digits={n-20}, first bad position from units={2*n-21}, "
          f"digit={lower_digits[first_bad]}")
