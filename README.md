# Simple prime divisors of neighbours of perfect powers


**Iulian Robert Andrei** · Independent researcher, Bucharest, Romania  
[GitHub](https://github.com/IulianRobert94) · [Email](mailto:andreiiulianrobert@gmail.com)


[Research note (PDF)](paper/powerful-neighbours-of-powers.pdf) · [Lean result](PowerNeighbours.lean) · [The exponent sum](FullSum.lean) · [Verification](verification/Lean.txt)

**For every integer $x\ge 2$ and every integer exponent $r\ge 5$, each of $x^r-1$ and $x^r+1$ has a prime divisor occurring exactly once.**

**No positive six-full integer has a positive powerful neighbour.** A positive integer is $k$-full when every prime divisor has exponent at least $k$. Powerful means 2-full. The unit counts as $k$-full.

In particular the cube of any powerful integer has only non-powerful positive neighbours. The six-full theorem allows unequal prime exponents. At order five we prove an explicit bound for any five-full integer $A$ adjacent to a powerful one, namely $A<188743680^5$. We finish the exact fifth powers in that interval.

An immediate consequence for [Erdős #936](https://www.erdosproblems.com/936) is the exact list for the two exponential sequences. For $n>0$, $2^n-1$ is powerful exactly at $n=1$, and $2^n+1$ exactly at $n=3$. The finiteness statements have prior proofs. We make no assertion about the factorial cases here.

## What this adds

[Mingze Gao's theorem](https://github.com/JonahGao786/consecutive-higher-powerful-integers/blob/4043c44cd9357a55945f36d2ea1b0632eda022e5/HigherPowerfulFive.lean) handles consecutive orders $a,b\ge3$ with $a+b\ge8$. The additional endpoints here are $(2,6)$ and $(6,2)$. Combining the theorems gives

> For $a,b\ge2$ and $a+b\ge8$, no positive $a$-full integer is followed by a $b$-full integer.

Equivalently, two consecutive powerful integers have prime divisors, one from each, with exponents summing to at most seven. Both lower bounds matter. The exponents in 127 and 128 sum to eight, but 127 is prime.

This result leaves [Erdős #366](https://www.erdosproblems.com/366) unresolved here. That problem asks for a 2-full integer followed by a 3-full integer. Stronger proposed classifications in the literature would imply the exclusion proved here under their respective inputs. See [the comparison with earlier work](PRIORITY.md).

## Proof

| Step | Where to check |
|---|---|
| The map $4U^2(1-U^2)=X$, with $\lvert X\rvert=A$ and $\lvert 1-X\rvert$ powerful | [Data](SharedLift/Data.lean) · [Complex estimates](SharedLift/Arch.lean) |
| The local estimates and height inequality | [Jets](SharedLift/Jets.lean) · [Root pairs](SharedLift/Pairs.lean) · [Height](SharedLift/Height.lean) |
| If $A$ is six-full, $A<2^{102}$ and, for even $A$, $A<2^{89}$ | [Flags](SixBound/Flags.lean) · [Both orders](SixBound.lean) |
| If $A$ is five-full, $A<188743680^5$ | [Square](FifthBound/Square.lean) · [Hexagonal](FifthBound/Hexagon.lean) · [Both orders](FifthBound.lean) |
| If $A=x^5$, then $x\pm1$ is powerful or five times a powerful integer, for the sign of the presumed powerful neighbour | [Reduction to 29,060 indices](FifthFinite/Structure.lean) · [Certificate](FifthFinite.lean) · [Both signs](FifthPower.lean) |
| 497,052 even and 610,910 odd candidates, both neighbours tested, no survivors | [Finite proof](SixFinite/README.md) · [Certificate](SixFinite.lean) |
| Both exclusions, including a comparison with the definition in Formal Conjectures | [SixFull.lean](SixFull.lean) |
| Order-sum theorem and the two prime exponents | [FullSum.lean](FullSum.lean) |

The three finite sums certify coverage as well as elimination. Neither an external classification nor a numerical search is assumed. The proof uses the cyclic inequality in [OpenAI's Beal formalization](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md), via [Gao's Project 04](https://doi.org/10.5281/zenodo.25419016).

## Reproduction

Use the pinned Lean toolchain. Build the finite parts separately to limit peak memory. The last two commands build Gao's additional finite certificates in batches and check the combined statement.

```sh
lake exe cache get
export LEAN_NUM_THREADS=3
lake build SixFinite
lake build FifthFinite
lake build
lake env lean PowerNeighbours.lean
python3 -B verification/gao.py
lake env lean FullSum.lean
```

The cache is optional. The batch wrapper can be replaced by `lake build HigherPowerfulFive` if enough memory is available. The final theorems report only `propext`, `Classical.choice` and `Quot.sound`. The finite computation uses kernel reduction. A fresh replay of the main result can be requested with `LEAN_NUM_THREADS=1 lake env leanchecker --fresh -v PowerNeighbours`.

The following optional checks reproduce the generated source and run a separate enumeration using only standard Python. The last two scripts enumerate six-full values as $d x^6$ with all prime exponents of $d$ between 7 and 11, and powerful indices as $s^3 t^2$ with square-free $s$, respectively. Both test remainders by exact integer roots.

```sh
python3 -B SixFinite/products.py
python3 -B SixFinite/certificates.py
python3 -B FifthFinite/products.py
python3 -B FifthFinite/certificates.py
python3 -B verification/independent.py
python3 -B verification/independent5.py
```

See [NOTICE](NOTICE), [the six-full certificate notice](SixFinite/NOTICE) and [the fifth-power certificate notice](FifthFinite/NOTICE). The licence is [Apache 2.0](LICENSE).

[GitHub Actions](https://github.com/IulianRobert94/powerful-neighbours-of-powers/actions) · [Software Heritage origin](https://archive.softwareheritage.org/browse/origin/?origin_url=https://github.com/IulianRobert94/powerful-neighbours-of-powers) · [Bibliographic record](PRIORITY.md)

OpenAI Codex was used as a research, proof development, verification and writing tool.
