# The finite certificate

This directory proves the finite part of the order-six neighbour result.
The Lean root is `SixFinite.lean`. Its theorem `SixFinite.exclude` takes
the two bounds from the analytic argument. It does not use a search
report as an assumption.

## Reproduction

Run these commands in the repository root with its pinned Lean toolchain.

```sh
python3 -B SixFinite/products.py
python3 -B SixFinite/certificates.py
LEAN_NUM_THREADS=3 lake --no-ansi --no-cache build SixFinite
```

The Python checks only reproduce the generated source. Add `--write` to
a Python command to regenerate the corresponding files intentionally.
The Lean build requires no Python. Run only one build of the same target
at a time because Lake writes the same intermediate files.

## Coverage

The terms and the decomposition of their finite sums come from
[Mingze Gao's Project 04](https://doi.org/10.5281/zenodo.25419016).
The local sweep has depth 17. It tests primes below 131072 and extends
the last exponent or chooses a strictly larger prime. The order-six
lower bound on every new exponent and the two size cutoffs prove
exhaustiveness. There are two disjoint sums.

| First term | Upper bound excluded from the range | Count |
|---|---:|---:|
| Even, starting from the factor 2⁶ | 2⁸⁹ | 497,052 |
| Odd, including one | 2¹⁰² | 610,910 |
| Total | | 1,107,962 |

Both possible neighbours are covered. Each candidate contributes one
plus 2³² if it passes the necessary tests in either direction.
Both certified sums are below 2³², which proves that there are no hits.
The generated reduction blocks use `decide +kernel`. Abstract lemmas
combine their sums. The Python generator only proposes these equalities.

## Necessary conditions for the neighbour

For any positive powerful integer b, the product of the distinct small
primes dividing b has square dividing b. After removing all their powers,
the remaining part r is still powerful. If all its primes exceed M and
r ≤ M⁵, it is a square or a cube. Indeed, any exponent at least three
leaves room for only one prime, to exponent three or four. If all
exponents equal two then r is a square.

The first short test takes M = 2¹⁶. If the remaining part exceeds M⁵,
the last test uses M = 2²⁰. In this case either b ≤ 2⁸⁹ or b is even
and b ≤ 2¹⁰². An even powerful integer is a multiple of four, so after
removing small prime powers the remainder is at most 2¹⁰⁰ in either
case. The prime products are certified in Lean. Modular obstructions
from Fermat's little theorem are used solely as necessary conditions
for squares and cubes.

The original and adapted source notices are recorded in [NOTICE](NOTICE).
