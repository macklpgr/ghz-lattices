"""Reproduce the constants and compare the ball profile with exact volumes.

The overlap of two unit balls with centers distance r apart has relative
volume integral_{r/2}^1 w(t) dt / integral_0^1 w(t) dt,
w(t)=(1-t^2)^((n-1)/2). Average over the radial density n*r^(n-1)
and interchange the order of integration. This yields the first formula
below. Chandler, Section 2, gives the second by symmetry in the lengths.
All integrations are rational for odd n. Decimal output is diagnostic.
"""
from fractions import Fraction
from math import comb, fsum, gamma, pi, sqrt


def ball(n):
    assert n >= 1 and n % 2 == 1
    m = (n - 1) // 2
    # Each monomial t^k contributes to total, upper cap and
    # integral_0^(1/2) (2t)^n w(t) dt, respectively.
    total = cap = low = Fraction()
    for j in range(m + 1):
        c, k = (-1)**j * comb(m, j), 2*j
        total += Fraction(c, k + 1)
        cap += Fraction(c, k + 1) * (1 - Fraction(1, 2**(k + 1)))
        low += Fraction(c, 2**(k + 1) * (n + k + 1))
    prob = (cap + low) / total
    assert prob == 3 * cap / (2 * total)
    assert 0 < prob < 1
    return prob


def main():
    g = sqrt(3) / 2
    denom = g**3 * sqrt(2*pi)
    K = gamma(2/3)**3 / denom
    C = (3/2)**3 / denom
    # Trigamma series with the first two Euler-Maclaurin tail terms.
    N = 10000
    t = N + 2/3
    variance = fsum(1/(j+2/3)**2 for j in range(N)) + 1/t + 0.5/t**2
    print(f"K = {K:.10f}")
    print(f"lambda = {0.75 + 4*variance/3:.10f}")
    print(f"ball constant = {C:.10f}")
    print(f"4/27 times ball constant = {4*C/27:.10f}")
    print(f"ratio = {27*K/(4*C):.10f}")
    assert ball(1) == Fraction(3, 4)
    assert ball(3) == Fraction(15, 32)
    print("n     sqrt(n) P_n / g^n     n (1 - sqrt(n) P_n / (C g^n))")
    for n in (11, 51, 101, 201, 401, 801):
        norm = float(ball(n)) * sqrt(n) / g**n
        print(f"{n:<6}{norm:.10f}          {n*(1-norm/C):.10f}")
    print(f"limit {C:.10f}          {0.75 + (4/3)*(3/2)**2:.10f}")


if __name__ == "__main__":
    main()
