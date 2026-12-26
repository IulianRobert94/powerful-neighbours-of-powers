#!/usr/bin/env python3
"""Independent exact cross-check. Uses no Lean data and no third-party packages."""
from math import gcd, isqrt, prod


def cube_root(n):
    x = 1 << ((n.bit_length() + 2) // 3)
    while True:
        y = (2 * x + n // (x * x)) // 3
        if y >= x:
            return x
        x = y


def primes_below(bound):
    table = bytearray(b"\x01") * bound
    for p in range(2, bound):
        if table[p]:
            yield p
            table[p*p::p] = bytes(len(range(p*p, bound, p)))


def parts(primes, bound, start, d=1):
    """For a six-full integer write A = d * x^6, exponents in d from 7 to 11."""
    yield d
    for pos in range(start, len(primes)):
        p = primes[pos]
        t = d * p**7
        if t > bound:
            break
        for _ in range(5):
            if t > bound:
                break
            yield from parts(primes, bound, pos + 1, t)
            t *= p


def candidates(primes, odd):
    bound = (1 << (102 if odd else 89)) - 1
    for d in parts(primes, bound, int(odd)):
        top = isqrt(cube_root(bound // d))
        first = 1 if odd or d % 2 == 0 else 2
        step = 2 if odd or first == 2 else 1
        for x in range(first, top + 1, step):
            yield d * x**6


def balanced_product(primes):
    if len(primes) < 80:
        return prod(primes)
    m = len(primes) // 2
    return balanced_product(primes[:m]) * balanced_product(primes[m:])


def survives(b, stages):
    if not b:
        return False
    for limit, P in stages:
        d = gcd(b, P)
        if b % (d*d):
            return False
        if d > 1:
            b //= d*d
            while (d := gcd(b, d)) > 1:
                b //= d
        if b <= limit**5:
            return isqrt(b)**2 == b or cube_root(b)**3 == b
    raise ArithmeticError("tail exceeds the guaranteed bound")


def main():
    primes = list(primes_below(2**20))
    stages, last = [], 0
    for limit in [64, 256, 4096, 65536, 2**20]:
        stages.append((limit, balanced_product([p for p in primes if last <= p < limit])))
        last = limit
    print(len(primes), "primes below 2^20", flush=True)
    for odd, count in [(False, 497052), (True, 610910)]:
        total = 0
        for a in candidates(primes, odd):
            total += 1
            for b in [a-1, a+1]:
                if survives(b, stages):
                    raise ArithmeticError(("unexpected survivor", a, b))
        if total != count:
            raise ArithmeticError(("count mismatch", total, count))
        print("odd" if odd else "even", total, "no survivors", flush=True)


if __name__ == "__main__":
    main()
