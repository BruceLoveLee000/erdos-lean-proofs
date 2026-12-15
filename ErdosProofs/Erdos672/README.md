# Erdős Problem 672: cubes, 39 ≤ k ≤ 44

[Problem 672](https://www.erdosproblems.com/672): can the product of an arithmetic progression of
positive integers `n, n + d, …, n + (k − 1)d` of length `k ≥ 4`, with `gcd(n, d) = 1`, be a
perfect power? Erdős believed not.

[`Main.lean`](Main.lean) proves that such a product is never a cube when `39 ≤ k ≤ 44`, assuming
one classical theorem:

| Theorem | Statement |
| --- | --- |
| `Erdos672Proof.cubes_39_44` | For `39 ≤ k ≤ 44`, `n, d > 0` and `gcd(n, d) = 1`, `∏_{i<k} (n + i d) ≠ q³`. |
| `Erdos672Proof.erdos_672_cubes_39_44` | `Erdos672.Erdos672With k 3` for `39 ≤ k ≤ 44`, the predicate of formal-conjectures. |

Both take the hypothesis `ThreeCubesInAP`: for `x, y > 0`, the numbers `x`, `x + y`, `x + 2y` are
not all cubes. Equivalently, `a³ + c³ = 2b³` has no solution in positive integers with `a < b < c`.
This is a classical theorem (Euler; Darmon and Merel proved `xⁿ + yⁿ = 2zⁿ` has only trivial
solutions for every `n ≥ 3`). It is not proved here; it is the only thing assumed. Lean checks
everything else.

## Prior work

For cubes, the best published range we know is `3 ≤ k ≤ 38`: L. Hajdu, Sz. Tengely and
R. Tijdeman, *Cubes in products of terms in arithmetic progression*, Publ. Math. Debrecen 74
(2009). For all exponents, K. Győry, L. Hajdu and Á. Pintér (2009) proved `4 ≤ k ≤ 34`.

We found no result covering cubes for `39 ≤ k ≤ 44`. We checked:

- the erdosproblems.com page, which does not list the cube results;
- Das, Laishram and Saradha (Acta Arith. 2018);
- K. Pratt, *Cubes from products of terms in progression with one term missing* (arXiv 2512.17821),
  which treats one missing term for `5 ≤ k ≤ 11`;
- K. Pratt, *Perfect powers with small exponents from products of terms in progression*
  (arXiv 2611.33008), which reaches cubes only for extremely large `k`.

If you know an earlier proof, please open an issue.

## How the proof works

The files build on each other from [`Sieve.lean`](Sieve.lean) to [`Sum.lean`](Sum.lean).

1. **Small-prime array** (`Sieve.lean`). If the product is a cube, a prime `p ≥ k` divides at most
   one term, so its exponent there is a multiple of 3. Each term is therefore a cube times a number
   whose prime factors are below `k`. For each prime `p < k`, record the exponents of `p` in the
   `k` terms mod 3. Because the terms are in progression, each column has a centre `j`: the
   exponent of `p` in term `i ≠ j` is the exponent of `p` in `|i − j|`. The column also sums to 0
   mod 3. So there are finitely many possible arrays (`Columns`).
2. **Character sieve** (`Cover.lean`, `Rescale.lean`, and the files up to `Sum.lean`). For a
   prime `Q ≡ 1 (mod 3)` and a cubic character `χ` mod `Q`, `χ(n + i d)` is fixed by the array
   alone. Since the terms are in progression mod `Q`, these values must follow an affine pattern
   (`Shape`).
3. **The finite check** (`goal_cubic_diagonal_seven`). For each `39 ≤ k ≤ 44`, the primes
   `1873, 163, 373, 103, 193, 61, 67` leave only *synchronized* arrays: every small prime has the
   same centre, or all exponents are 0. This is a finite computation that the Lean kernel checks
   in full, with `decide` and no `native_decide`.
4. **Three cubes** (`Cert.obstruct`, `puncture_cert`, `zero_cert`). From a synchronized array,
   three terms can be rescaled into three cubes in arithmetic progression, which `ThreeCubesInAP`
   excludes.

The same reduction works for any exponent `l` with the classical theorem for `l`-th powers. The
open part is step 3: a set of auxiliary primes that passes the finite check for every `(k, l)`.
Here it is done for `l = 3` and `39 ≤ k ≤ 44`.

## Check it

From the repository root:

```bash
lake exe cache get
lake build ErdosProofs.Erdos672.Axioms
```

The build prints the axioms of both theorems. Each lists only `propext`, `Classical.choice` and
`Quot.sound`.

## How this proof was found

The proof was found by an automated proof-search framework. The framework ran Codex sessions with
GPT-6.3-astra at high reasoning effort, with web access, for one 8-hour run of three rounds.

- **The target.** The framework first surveyed the literature and fixed `k ≤ 38` as the known
  range for cubes. When its estimate for the full problem fell below a threshold, a review it runs
  named the first cube gap, `k = 39`. Its planner then set `39 ≤ k ≤ 44` as a target.
- **The proof.** The character-sieve idea came from an exploratory session in the first round,
  which cited the method of Győry, Hajdu and Pintér. Later rounds continued from that session's
  Lean files, found the seven primes, and completed the finite check.
- **What was not done.** The framework stated the theorem on three cubes as an open goal but did
  not prove it.

The Lean code in this directory is the run's, with module names changed. The theorems in
`Main.lean`, the comments there and this README were written with Claude (Anthropic). No human
wrote the mathematical argument.
