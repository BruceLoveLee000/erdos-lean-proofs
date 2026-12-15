/-
Copyright 2026 Bruce Lee.
Released under the Apache License, Version 2.0.
-/
module

public import Erdos672Cubes.Statement
public import Erdos672Cubes.Sum
public import Erdos672Cubes.ThreeCubes

/-!
# Erdős Problem 672 for cubes, `39 ≤ k ≤ 44`

[Erdős Problem 672](https://www.erdosproblems.com/672) asks whether the product of `k ≥ 4` terms
of an arithmetic progression `n, n + d, …, n + (k - 1) d` of positive integers with
`gcd(n, d) = 1` can be a perfect power. Hajdu, Tengely and Tijdeman (2009) showed that it is
never a cube for `3 ≤ k ≤ 38`.

This file shows that it is never a cube for `39 ≤ k ≤ 44`. The proof uses one classical theorem:
three positive cubes are never in non-trivial arithmetic progression (`x³ + z³ = 2y³` has only the
solutions `x = y = z`, Euler). That theorem is `ThreeCubesInAP`, proved in `ThreeCubes.lean` as
`threeCubesInAP`.

* `erdos_672_cubes` states the result with the product written out.
* `erdos_672_cubes_formal` states it as `Erdos672.Erdos672With k 3`, the predicate of
  google-deepmind/formal-conjectures.
* `cubes_39_44` and `erdos_672_cubes_39_44` are the same statements with `ThreeCubesInAP` as a
  hypothesis; the unconditional theorems discharge it with `threeCubesInAP`.

The proof (files `Sieve.lean` to `Sum.lean`) writes each term as a cube times a number whose
prime factors are below `k`, and records those factors' exponents mod 3 in an array. A sieve with
the cubic characters modulo the primes `1873, 163, 373, 103, 193, 61, 67` leaves only arrays in
which every small prime is centred at the same term. From such an array, rescaling three terms
gives three cubes in arithmetic progression, which `ThreeCubesInAP` excludes.

## The port

The files in `Erdos672Cubes/` are `ErdosProofs/Erdos672/` from the root of this repository, which
builds against formal-conjectures on Lean v4.33.1, ported to Lean v4.35.0 and Mathlib alone. The
changes are:

* Every file is a module (`module`, `public import`, `@[expose] public section`), so that the
  definitions checked by `decide +kernel` stay unfoldable in the files that import them.
* `Sieve.lean` imports `Mathlib` instead of `FormalConjectures.ErdosProblems.«672»`, and this file
  imports the definitions `Set.IsAPOfLengthWith` and `Erdos672.Erdos672With` from
  `Erdos672Cubes.Statement`, which copies them verbatim from formal-conjectures.
* In `Cube1873.lean`, lemmas `two` and `three`, `norm_num` now rewrites `Nat.factorization` at a
  prime to `padicValNat` through the simp lemma `Nat.factorization_def`; the calls became
  `norm_num [-Nat.factorization_def]`, which leaves the hypotheses in their previous form.
* The deprecated `if_pos`, `if_neg`, `if_true` and `if_false` became `ite_eq_left`,
  `ite_eq_right`, `ite_true` and `ite_false`.

The proofs are otherwise unchanged. In particular every `decide +kernel` check and every
`maxHeartbeats` and `maxRecDepth` setting is as in the original.
-/

@[expose] public section

namespace Erdos672Proof

open Finset APSieve

theorem rigid_of_threeCubes (h : ThreeCubesInAP) : Rigid 3 := by
  intro x y hx hy hp
  exact h x y hx hy (by simpa [width] using hp)

/-- Erdős Problem 672 for cubes and `39 ≤ k ≤ 44`, with the product written out, from the theorem
on three cubes in arithmetic progression. See `erdos_672_cubes` for the unconditional form. -/
theorem cubes_39_44 (h : ThreeCubesInAP) :
    ∀ k n d q : ℕ, 39 ≤ k → k ≤ 44 → 0 < n → 0 < d → Nat.Coprime n d →
      (∏ i ∈ range k, (n + i * d)) ≠ q ^ 3 := by
  intro k n d q hk hu hn hd hc
  exact ((goal_cubic_diagonal_seven k hk hu).cover (by omega)).excludes (by omega) (by decide)
    (rigid_of_threeCubes h) n d q hn hd hc

/-- Erdős Problem 672 for cubes and `39 ≤ k ≤ 44`, in the formal-conjectures form, from the theorem
on three cubes in arithmetic progression. See `erdos_672_cubes_formal` for the unconditional
form. -/
theorem erdos_672_cubes_39_44 (h : ThreeCubesInAP) (k : ℕ) (hk : 39 ≤ k) (hu : k ≤ 44) :
    Erdos672.Erdos672With k 3 := by
  intro s _ n hn d hd hg hap q heq
  have hs : s = (range k).image (fun i => n + i * d) := by
    ext x
    change x ∈ (s : Set ℕ) ↔ _
    rw [hap.2]
    simp
  have hinj : Set.InjOn (fun i : ℕ => n + i * d) ↑(range k) := by
    intro i _ j _ hij
    exact Nat.mul_right_cancel hd (Nat.add_left_cancel hij)
  rw [hs, prod_image hinj] at heq
  exact cubes_39_44 h k n d q hk hu hn hd hg heq

/-- **Erdős Problem 672 for cubes and `39 ≤ k ≤ 44`**, with the product written out. -/
theorem erdos_672_cubes :
    ∀ k n d q : ℕ, 39 ≤ k → k ≤ 44 → 0 < n → 0 < d → Nat.Coprime n d →
      (∏ i ∈ range k, (n + i * d)) ≠ q ^ 3 :=
  cubes_39_44 threeCubesInAP

/-- **Erdős Problem 672 for cubes and `39 ≤ k ≤ 44`**, in the formal-conjectures form. -/
theorem erdos_672_cubes_formal (k : ℕ) (hk : 39 ≤ k) (hu : k ≤ 44) :
    Erdos672.Erdos672With k 3 :=
  erdos_672_cubes_39_44 threeCubesInAP k hk hu

end Erdos672Proof
