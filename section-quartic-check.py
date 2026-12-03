"""Exact arithmetic for the genus-two example. Run with plain Python 3."""
from fractions import Fraction
from itertools import product
from math import gcd


def point_counts(p, nonsquare):
    """Return counts over F_p and F_p[s]/(s^2-nonsquare), including both infinities."""
    assert pow(nonsquare, (p - 1) // 2, p) == p - 1
    field = list(product(range(p), repeat=2))

    def mul(x, y):
        a, b = x
        c, d = y
        return (a*c + nonsquare*b*d) % p, (a*d + b*c) % p

    def rhs(x):
        a, b = x
        x2 = mul(x, x)
        x4 = mul(x2, x2)
        return mul(((x2[0] + 2*a + 2) % p, (x2[1] + 2*b) % p), ((x4[0] + 1) % p, x4[1]))

    counts = []
    for elements in ([x for x in field if x[1] == 0], field):
        squares = [mul(y, y) for y in elements]
        counts.append(2 + sum(squares.count(rhs(x)) for x in elements))
    return counts


def weil(p, r, s):
    trace = p + 1 - r
    twice_middle = trace**2 - (p**2 + 1 - s)
    assert twice_middle % 2 == 0
    return [1, -trace, twice_middle//2, -p*trace, p**2]


def sqrt_at_infinity():
    # Ascending powers of t in t^6 h(1/t)g(1/t), with the + sheet chosen.
    sextic = [1, 2, 2, 0, 1, 2, 2]
    root = [Fraction(1)]
    for n in range(1, len(sextic)):
        cross_terms = sum(root[i]*root[n-i] for i in range(1, n))
        root.append(Fraction(sextic[n] - cross_terms, 2))
    return root


def main():
    orders = []
    for p, nonsquare, expected in [(5, 2, [6, 30]), (7, 3, [12, 54]), (11, 2, [12, 142])]:
        counts = point_counts(p, nonsquare)
        assert counts == expected
        coeff = weil(p, *counts)
        orders.append(sum(coeff))
        print(f"p={p}  N1,N2={counts}  P_p={coeff} (descending)  #J={sum(coeff)}")
        if p == 7:
            assert [a % 3 for a in coeff] == [1]*5
            assert [pow(3, n, 5) for n in range(1, 5)] == [3, 4, 2, 1]
    assert gcd(*orders) == 4
    for i, ell in enumerate((5, 7, 11)):
        assert any(order % ell for j, order in enumerate(orders) if j != i)
    root = sqrt_at_infinity()
    det = root[5]**2 - root[4]*root[6]
    assert root[4:] == [Fraction(7, 8), Fraction(3, 8), Fraction(1, 16)]
    assert det == Fraction(11, 128)
    print(f"t^3 y coefficients through t^6={list(map(str, root))}, determinant={det}")


if __name__ == "__main__":
    main()
