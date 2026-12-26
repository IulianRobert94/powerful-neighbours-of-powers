#!/usr/bin/env python3
"""Independent audit of the fifth-power range using square times cube.
Run with Python 3.10+ and no dependencies. No Lean certificate is read.
"""
from math import gcd, isqrt, prod

BOUND = 189_500_000
STOP = 5_242_880


def primes(stop):
    flags = bytearray(b"\1") * stop
    for p in range(2, stop):
        if flags[p]:
            yield p
            if p*p < stop:
                flags[p*p::p] = bytes((stop-1)//p - p + 1)


def tree_product(data):
    if len(data) < 128:
        return prod(data)
    m = len(data) // 2
    return tree_product(data[:m]) * tree_product(data[m:])


def powerful_indices():
    # Unique expression u = d^3 e^2 with d square-free.
    d = 1
    while d**3 <= BOUND:
        if all(d % (t*t) for t in range(2, isqrt(d)+1)):
            for e in range(1, isqrt(BOUND // d**3)+1):
                yield d**3 * e**2
        d += 1


def remove(n, factors):
    while (d := gcd(n, factors)) > 1:
        n //= d
    return n


def power_shape(r):
    if isqrt(r)**2 == r:
        return True
    lo, hi = 0, 1 << ((r.bit_length()+2)//3)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**3 < r:
            lo = mid
        else:
            hi = mid
    return hi**3 == r


def main():
    ps = [p for p in primes(STOP) if p % 10 == 1]
    limits = (1 << 10, 1 << 16, STOP)
    levels = [(m, tree_product([p for p in ps if p < m])) for m in limits]
    checked = [0]*len(levels)
    tested = 0
    indices = set(powerful_indices())
    assert len(indices) == 29_060
    for u in sorted(indices):
        for n in (u, 5*u):
            if n > BOUND:
                continue
            for sign in (-1, 1):
                x = n - sign
                if x < 1:
                    continue
                b = x**5 + sign
                assert b % n == 0
                t = remove(b // n, 5*n)
                assert t < 2**110
                tested += 1
                for i, (limit, product) in enumerate(levels):
                    checked[i] += 1
                    small = gcd(t, product)
                    if t % (small*small):
                        break
                    t = remove(t, small)
                    if t <= limit**5:
                        assert not power_shape(t), (x, sign, t)
                        break
                else:
                    raise AssertionError((x, sign, t))
    print("Primes congruent to 1 mod 10 below", STOP, "=", len(ps))
    print("Powerful indices:", len(indices))
    print("Signed tests with possible repetitions:", tested)
    print("Tests at successive levels:", checked)
    print("Survivors: 0")


if __name__ == "__main__":
    main()
