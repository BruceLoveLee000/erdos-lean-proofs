/-
Copyright 2025 The Formal Conjectures Authors.
Copyright 2026 Bruce Lee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Erdős Problem 672, as defined in formal-conjectures

This module copies, from
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
at commit `c6f4b4bdab8fdabb19191a8a1648be21b81253b0`, the two definitions that the statement of
Erdős Problem 672 uses:

* `Set.IsAPOfLengthWith`, from `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`;
* `Erdos672.Erdos672With`, from `FormalConjectures/ErdosProblems/672.lean`.

The definitions are unchanged. formal-conjectures is not a dependency because it does not yet
build with the Lean toolchain this project uses. `Challenge.lean` restates the two definitions,
and Comparator checks that the restatements agree with the definitions here.
-/

@[expose] public section

variable {α : Type*} [AddCommMonoid α]

/--
A set $S$ is an arithmetic progression of length $l$ with first term $a$ and difference $d$
if $S = \{a, a + d, ..., a + (l - 1)d\}$, if $l$ if finite, else $S = \{a, a + d, a + 2d, ...\}.
This can be written as `s.IsAPOfLengthWith l a d`, where `l : ℕ∞` may take the infinite
value `⊤`.
-/
def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

namespace Erdos672

/-- Erdős problem 672 conjectures that the below holds for any $k ≥ 4$ and $l > 1$. -/
def Erdos672With (k l : ℕ) : Prop :=
  ∀ (s : Finset ℕ), s.card = k → ∀ᵉ (n > 0) (d > 0), n.gcd d = 1 →
    Set.IsAPOfLengthWith s k n d → ∀ q, ∏ i ∈ s, i ≠ q ^ l

end Erdos672
