/-
Copyright 2026 Bruce Lee.
Released under the Apache License, Version 2.0.
-/
import FormalConjectures.ErdosProblems.«672»
import ErdosProofs.Erdos672.Sum

/-!
# Erdős Problem 672 for cubes, `39 ≤ k ≤ 44`

[Erdős Problem 672](https://www.erdosproblems.com/672) asks whether the product of `k ≥ 4` terms
of an arithmetic progression `n, n + d, …, n + (k - 1) d` of positive integers with
`gcd(n, d) = 1` can be a perfect power. Hajdu, Tengely and Tijdeman (2009) showed that it is
never a cube for `3 ≤ k ≤ 38`.

This file shows that it is never a cube for `39 ≤ k ≤ 44`, assuming one classical theorem: three
positive cubes are never in non-trivial arithmetic progression (`x³ + z³ = 2y³` has only the
solutions `x = y = z`, Euler and Legendre; also the case `n = 3` of Darmon–Merel). That theorem is
the hypothesis `ThreeCubesInAP`; nothing else is assumed.

* `cubes_39_44` states the result with the product written out.
* `erdos_672_cubes_39_44` states it as `Erdos672.Erdos672With k 3`, the predicate of
  google-deepmind/formal-conjectures.

The proof (files `Sieve.lean` to `Sum.lean`) writes each term as a cube times a number whose
prime factors are below `k`, and records those factors' exponents mod 3 in an array. A sieve with
the cubic characters modulo the primes `1873, 163, 373, 103, 193, 61, 67` leaves only arrays in
which every small prime is centred at the same term. From such an array, rescaling three terms
gives three cubes in arithmetic progression, which `ThreeCubesInAP` excludes.
-/

namespace Erdos672Proof

open Finset APSieve

/-- The classical theorem assumed: no three positive cubes are in non-trivial arithmetic
progression. For `x, y > 0`, the numbers `x`, `x + y`, `x + 2y` are not all cubes. -/
def ThreeCubesInAP : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y → ¬ ∀ s < 3, ∃ t : ℕ, x + s * y = t ^ 3

theorem rigid_of_threeCubes (h : ThreeCubesInAP) : Rigid 3 := by
  intro x y hx hy hp
  exact h x y hx hy (by simpa [width] using hp)

/-- Erdős Problem 672 for cubes and `39 ≤ k ≤ 44`, with the product written out, assuming the
classical theorem on three cubes in arithmetic progression. -/
theorem cubes_39_44 (h : ThreeCubesInAP) :
    ∀ k n d q : ℕ, 39 ≤ k → k ≤ 44 → 0 < n → 0 < d → Nat.Coprime n d →
      (∏ i ∈ range k, (n + i * d)) ≠ q ^ 3 := by
  intro k n d q hk hu hn hd hc
  exact ((goal_cubic_diagonal_seven k hk hu).cover (by omega)).excludes (by omega) (by decide)
    (rigid_of_threeCubes h) n d q hn hd hc

/-- Erdős Problem 672 for cubes and `39 ≤ k ≤ 44`, in the formal-conjectures form, assuming the
classical theorem on three cubes in arithmetic progression. -/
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

end Erdos672Proof
