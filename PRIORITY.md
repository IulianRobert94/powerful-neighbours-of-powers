# Provenance and comparison with earlier work


**Iulian Robert Andrei** · Independent researcher, Bucharest, Romania  
[GitHub](https://github.com/IulianRobert94) · [Email](mailto:andreiiulianrobert@gmail.com)


## What is proved

Each of $x^r-1$ and $x^r+1$ has a prime divisor of exponent one for all $x\ge 2$, $r\ge 5$. This includes an analytic bound of $188743680^5$ for a general five-full integer adjacent to a powerful one and a finite proof for exact fifth powers. We do not exclude every five-full integer in the remaining interval.

For positive integers with absolute difference one, the orders $(6,2)$ are impossible in either direction. The result extends [Mingze Gao's order-sum theorem](https://github.com/JonahGao786/consecutive-higher-powerful-integers/blob/4043c44cd9357a55945f36d2ea1b0632eda022e5/HigherPowerfulFive.lean) to orders at least two with sum at least eight. The additional endpoint is proved without assuming an external computation or an additional spectral inequality.

The [source question](https://www.erdosproblems.com/366) and its [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/685248b9d6c7d694d8f07fa39723ebd7d4c32768/FormalConjectures/ErdosProblems/366.lean) use orders $(2,3)$. This work does not decide the original question. [SixFull.lean](SixFull.lean) uses a local copy of the one-line [Nat.Full definition](https://github.com/google-deepmind/formal-conjectures/blob/685248b9d6c7d694d8f07fa39723ebd7d4c32768/FormalConjecturesForMathlib/Data/Nat/Full.lean), proves equivalence to the divisibility predicate and supplies the two statements with orders 2 and 6.

For [Erdős #936](https://www.erdosproblems.com/936), the local predicates in [PowerNeighbours.lean](PowerNeighbours.lean) expand to the definitions of [EventuallyNotPowerful](https://github.com/google-deepmind/formal-conjectures/blob/685248b9d6c7d694d8f07fa39723ebd7d4c32768/FormalConjectures/ErdosProblems/936.lean) and Powerful in Formal Conjectures at the same revision. We prove the two exponential finiteness statements as corollaries of exact classifications for $n>0$. No factorial statement or platform acceptance is claimed here.

## Attribution and scope

- [OpenAI's proved cyclic input and the scope of the formalization](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md) underpin the argument via [Brocard.spectral_input](https://github.com/JonahGao786/consecutive-higher-powerful-integers/blob/4043c44cd9357a55945f36d2ea1b0632eda022e5/Brocard/Large.lean).
- [Gao's Project 04](https://doi.org/10.5281/zenodo.25419016), [record PALOMAR-2026-12-21-000028](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000028), provides the starting point for the analytic and finite tools. The repository uses its unmodified Lean dependency and identifies the local adaptations in [NOTICE](NOTICE), [SixFinite/NOTICE](SixFinite/NOTICE) and [FifthFinite/NOTICE](FifthFinite/NOTICE). The Palomar record is for Gao's work.
- The calculation here uses two simple roots and a double root over zero for the map $4U^2(1-U^2)$, with two double roots over one. The local estimates, including the prime two, yield different bounds for odd and even inputs. The finite proof extends the prime range and uses a square-or-cube test tailored to a powerful neighbour. Neither the basic polynomial identity nor the general idea of using a sieve is presented as new.

## Prior and related results

| Source | Relation |
|---|---|
| [Jain, Theorem 1.1](https://aixiv.online/abs/2612.04352) | The reported search through $10^{31}$ contains the whole interval required here. We give a separate kernel proof for the narrower six-full set. |
| [Pineda Montoya, Theorem B(b), pp. 4–5 and §3](https://hexagonmath.org/pdf/2612.03045v2#page=4) and [Lean proof](https://doi.org/10.5281/zenodo.25386476) | For all coprime $a>b\ge1$ and $r\ge11$, each of $a^r\pm b^r$ has a simple prime divisor. He also treats $r\ge5$ through $a^r\le2^{105}$ and gives further conditional results. Our $b=1$ proof works for all $r\ge5$ with no height restriction. The cyclic input is shared. His ratio uses two square roots of a sum and difference, with four elements in the stable set. Here the set has at most eight elements. |
| [Pham, Theorems 1.1–1.2](https://hexagonmath.org/pdf/2612.04746v1#page=2) | Conditional binary forms results for sums from exponent 11 and differences from exponent 12. |
| [Le](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000095), [Guillabert](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000038), [Pham, Corollary 5.1](https://hexagonmath.org/pdf/2612.03202v1#page=8) and [Pineda Montoya, Theorem A](https://hexagonmath.org/pdf/2612.03045v2#page=4) | Prior work on #936 includes Lean proofs of finiteness and the same exact power-of-two exceptions under stated comparison hypotheses. We do not claim priority for #936. |
| [Pham, Theorem 1.4](https://hexagonmath.org/pdf/2612.03212v2#page=5) | Height estimates for a wider family of coprime $(2,q,r)$-full sums with $6\le q\le r$, with explicit hypotheses. |
| [DeLise](https://hexagonmath.org/2612.03010v1) and [An](https://github.com/dawncx0825/JSP000302-Erdos366) | Related proposals for the directed $(2,3)$ problem, based on other spectral inputs. |
| [justin, Corollary 2](https://hexagonmath.org/pdf/2612.02830v1#page=2) and [Pineda Montoya, Theorem B](https://hexagonmath.org/pdf/2612.06748v1#page=3) | Their stronger proposed two-sided conclusions imply the exclusion here if one takes the stated inputs. The only possible cube-full entries would be 8 and 12167. Neither is five-full. |

## Literature search

The search of 26 December 2026 covered the catalogue, [ProofXiv](https://proofxiv.org/problems/erdos-problem-366-erdos-366), published code and Lean declarations on GitHub, Palomar, Hexagon, Zenodo and indexed mathematical literature. Terms included “six-full”, “6-full”, “powerful neighbour”, “consecutive higher-powerful”, “Erdos366”, “IsKFull 6”, “IsKFull 2”, “no_consecutive_of_sum”, “sum of orders”, “spectral height”, “fifth powers”, “five-full”, “powerful binary forms”, “simple prime divisors”, “power sums”, “cyclotomic values”, “EventuallyNotPowerful” and “Lean”.

I found no prior complete kernel-checked derivation for either this specific mixed-order endpoint in both directions or the full exponent-five-and-above assertion with second base one. The stronger proposals above preclude a blanket claim that the conclusion was never stated or implied before. The search cannot certify worldwide priority. No peer review is implied.

[Software Heritage origin](https://archive.softwareheritage.org/browse/origin/?origin_url=https://github.com/IulianRobert94/powerful-neighbours-of-powers) · A Zenodo DOI has not been assigned to this version. OpenAI Codex assisted as a research, verification and writing tool.

## Public record

The initial public version is dated 26 December 2026. See the [commit history](https://github.com/IulianRobert94/powerful-neighbours-of-powers/commits/main/) for the timestamp and [GitHub Actions](https://github.com/IulianRobert94/powerful-neighbours-of-powers/actions) for the status of the public verification. A public timestamp establishes availability of this version. Worldwide priority requires separate bibliographic evidence.
