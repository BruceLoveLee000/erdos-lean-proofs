/-
Copyright 2026 Bruce Lee.
Released under the Apache License, Version 2.0.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card

/-!
# Erdős Problem 672 for cubes, `39 ≤ k ≤ 44`: statements

[Erdős Problem 672](https://www.erdosproblems.com/672) asks whether the product of `k ≥ 4` terms
of an arithmetic progression `n, n + d, …, n + (k - 1) d` of positive integers with
`gcd(n, d) = 1` can be a perfect power. Hajdu, Tengely and Tijdeman (2009) showed that it is
never a cube for `3 ≤ k ≤ 38`.

This file states the three results that `Solution.lean` proves:

* `Erdos672Proof.erdos_672_cubes`: for `39 ≤ k ≤ 44`, `n, d > 0` and `gcd(n, d) = 1`, the
  product `∏_{i < k} (n + i d)` is not a cube.
* `Erdos672Proof.erdos_672_cubes_formal`: the same result for each `39 ≤ k ≤ 44`, stated as
  `Erdos672.Erdos672With k 3`, the predicate of
  [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
  (`FormalConjectures/ErdosProblems/672.lean`).
* `Erdos672Proof.threeCubesInAP`: three positive cubes are never in non-trivial arithmetic
  progression (Euler). The proof of the first two results uses it.

## Conventions

The two definitions `Set.IsAPOfLengthWith` and `Erdos672.Erdos672With` restate, with the same
names and the same bodies, the definitions of formal-conjectures. Only Mathlib is imported
here, so the definitions are restated rather than imported; Comparator checks that they agree
with the copies in the proof development, which are taken verbatim from formal-conjectures.

* `Set.IsAPOfLengthWith s l a d` says that `s` is `{a, a + d, …, a + (l - 1) d}` and has
  exactly `l` elements. In `Erdos672With` it is applied to a `Finset ℕ` coerced to a set, so with
  `d > 0` the set `s` is exactly the `k` terms `n + i d`, `i < k`, and `∏ i ∈ s, i` is their
  product.
* `Erdos672Proof.ThreeCubesInAP` is the statement of the three-cubes theorem, as defined in the
  proof development.
-/

@[expose] public section

variable {α : Type*} [AddCommMonoid α]

/--
A set $S$ is an arithmetic progression of length $l$ with first term $a$ and difference $d$
if $S = \{a, a + d, ..., a + (l - 1)d\}$, if $l$ if finite, else $S = \{a, a + d, a + 2d, ...\}.
This can be written as `s.IsAPOfLengthWith l a d`, where `l : ℕ∞` may take the infinite
value `⊤`.

This is `Set.IsAPOfLengthWith` from formal-conjectures.
-/
def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

namespace Erdos672

/-- Erdős problem 672 conjectures that the below holds for any $k ≥ 4$ and $l > 1$: no product of
the `k` terms of an arithmetic progression of positive integers with coprime first term and
difference is an `l`-th power.

This is `Erdos672.Erdos672With` from formal-conjectures. -/
def Erdos672With (k l : ℕ) : Prop :=
  ∀ (s : Finset ℕ), s.card = k → ∀ᵉ (n > 0) (d > 0), n.gcd d = 1 →
    Set.IsAPOfLengthWith s k n d → ∀ q, ∏ i ∈ s, i ≠ q ^ l

end Erdos672

namespace Erdos672Proof

open Finset

/-- No three positive cubes are in non-trivial arithmetic progression: for `x, y > 0`, the numbers
`x`, `x + y`, `x + 2y` are not all cubes. -/
def ThreeCubesInAP : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y → ¬ ∀ s < 3, ∃ t : ℕ, x + s * y = t ^ 3

/-- **Erdős Problem 672 for cubes and `39 ≤ k ≤ 44`**, with the product written out: if
`39 ≤ k ≤ 44`, `n, d > 0` and `gcd(n, d) = 1`, then `n (n + d) ⋯ (n + (k - 1) d)` is not a
cube. -/
theorem erdos_672_cubes :
    ∀ k n d q : ℕ, 39 ≤ k → k ≤ 44 → 0 < n → 0 < d → Nat.Coprime n d →
      (∏ i ∈ range k, (n + i * d)) ≠ q ^ 3 := by
  sorry

/-- **Erdős Problem 672 for cubes and `39 ≤ k ≤ 44`**, in the formal-conjectures form:
`Erdos672.Erdos672With k 3` holds for every `39 ≤ k ≤ 44`. -/
theorem erdos_672_cubes_formal (k : ℕ) (hk : 39 ≤ k) (hu : k ≤ 44) :
    Erdos672.Erdos672With k 3 := by
  sorry

/-- **Three cubes in arithmetic progression** (Euler). For `x, y > 0`, the numbers `x`, `x + y`,
`x + 2y` are not all cubes. -/
theorem threeCubesInAP : ThreeCubesInAP := by
  sorry

end Erdos672Proof
