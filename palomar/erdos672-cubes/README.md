# Erdős Problem 672 for cubes, 39 ≤ k ≤ 44 (Palomar project)

This directory is a self-contained Lean project in the layout of the
[Palomar registry](https://palomar-registry.org). It contains the proof of the cube case
`39 ≤ k ≤ 44` of [Erdős Problem 672](https://www.erdosproblems.com/672) from
[`ErdosProofs/Erdos672`](../../ErdosProofs/Erdos672), ported so that it builds on Lean v4.35.0
with Mathlib alone.

## The problem and the result

Problem 672 asks whether the product of an arithmetic progression of positive integers
`n, n + d, …, n + (k − 1)d` of length `k ≥ 4`, with `gcd(n, d) = 1`, can be a perfect power.
Erdős believed not. For cubes, Hajdu, Tengely and Tijdeman (Publ. Math. Debrecen 74, 2009) proved
it for `3 ≤ k ≤ 38`.

[`Challenge.lean`](Challenge.lean) states, and [`Solution.lean`](Solution.lean) proves:

| Theorem | Statement |
| --- | --- |
| `Erdos672Proof.erdos_672_cubes` | For `39 ≤ k ≤ 44`, `n, d > 0` and `gcd(n, d) = 1`, `∏_{i<k} (n + i d) ≠ q³`. |
| `Erdos672Proof.erdos_672_cubes_formal` | `Erdos672.Erdos672With k 3` for `39 ≤ k ≤ 44`, the predicate of formal-conjectures. |
| `Erdos672Proof.threeCubesInAP` | For `x, y > 0`, the numbers `x`, `x + y`, `x + 2y` are not all cubes (Euler). |

The first two theorems use the third. See
[`ErdosProofs/Erdos672/README.md`](../../ErdosProofs/Erdos672/README.md) for prior work and an
outline of the proof.

## Files

| File | Contents |
| --- | --- |
| [`Challenge.lean`](Challenge.lean) | The definitions and the three statements, importing only Mathlib. |
| [`Solution.lean`](Solution.lean) | Imports the proof development, which proves the three statements under the same names. |
| [`Erdos672Cubes/Statement.lean`](Erdos672Cubes/Statement.lean) | `Set.IsAPOfLengthWith` and `Erdos672.Erdos672With`, copied verbatim from formal-conjectures. |
| [`Erdos672Cubes/Sieve.lean`](Erdos672Cubes/Sieve.lean) … [`Erdos672Cubes/Sum.lean`](Erdos672Cubes/Sum.lean) | The sieve proof and its finite checks. |
| [`Erdos672Cubes/ThreeCubes.lean`](Erdos672Cubes/ThreeCubes.lean) | The three-cubes theorem, by Euler's descent in `ℤ[ζ₃]`. |
| [`Erdos672Cubes/Main.lean`](Erdos672Cubes/Main.lean) | The main theorems: [`ErdosProofs/Erdos672/Main.lean`](../../ErdosProofs/Erdos672/Main.lean), ported to Lean v4.35.0. |
| [`comparator.json`](comparator.json) | The [Comparator](https://github.com/leanprover/comparator) configuration. |
| [`formalization.yaml`](formalization.yaml) | Provenance, classification, automation and review metadata. |

## Why the definitions are copied

formal-conjectures builds with Lean v4.33.1, but Palomar requires Lean v4.35.0-rc2 or later, so
this project cannot depend on it. `Erdos672Cubes/Statement.lean` instead copies the two
definitions that `Erdos672With` needs, `Set.IsAPOfLengthWith` and `Erdos672.Erdos672With`, from
formal-conjectures at commit `c6f4b4bdab8fdabb19191a8a1648be21b81253b0`.

`Challenge.lean` restates these two definitions with the same bodies, and also
`Erdos672Proof.ThreeCubesInAP`, the statement of the three-cubes theorem as defined in
`ThreeCubes.lean`. Comparator checks that the restated definitions are the same terms as those
used by the proof. We also checked that, printed with `pp.all`, the three definitions and the
three theorem statements in `Challenge.lean` are identical to those of `Solution.lean` and of the
original development built against formal-conjectures.

## The port

The files in `Erdos672Cubes/` are those of `ErdosProofs/Erdos672`, made into modules, with
formal-conjectures replaced by `Erdos672Cubes/Statement.lean`. Two `norm_num` calls exclude a
Mathlib simp lemma that is new on this toolchain, and deprecated lemma names are replaced; the
changes are listed in the docstring of `Erdos672Cubes/Main.lean`. Every `decide +kernel` check is
unchanged and is still evaluated by the kernel, with no `native_decide`.

## Check it

From this directory:

```bash
lake exe cache get
lake build
lake comparator --config comparator.json
```

`lake comparator` ships with the Lean toolchain and needs
[bubblewrap](https://github.com/containers/bubblewrap) (Linux). It checks that `Solution` proves
the statements of `Challenge` with only `propext`, `Classical.choice` and `Quot.sound`, and
replays the proof through Lean's kernel. Add `--paranoid` to also run lean4lean, NanoDa,
con-leche and con-ron.

`Solution.lean` builds without warnings, and `#print axioms` of each of the three theorems lists
only `propext`, `Classical.choice` and `Quot.sound`.

## How the proof was found

The sieve proof was found by an automated proof-search framework, which ran Codex sessions with
GPT-6.3-astra, with web access, and was checked by the Lean kernel. The framework left the
three-cubes theorem as an open hypothesis; its proof, `ThreeCubes.lean`, was written afterwards
with Claude (Anthropic), which also wrote the final theorems, the comments and the documentation,
and ported the development to this layout. No human wrote the mathematical argument, and no human
has reviewed it; correctness rests on the kernel checks.

## License

Apache License 2.0; see the repository [LICENSE](../../LICENSE).
`Erdos672Cubes/Statement.lean` and the definitions restated in `Challenge.lean` contain material
from formal-conjectures, also Apache-2.0, copyright The Formal Conjectures Authors.
