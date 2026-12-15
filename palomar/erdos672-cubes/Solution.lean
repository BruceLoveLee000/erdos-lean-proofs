/-
Copyright 2026 Bruce Lee.
Released under the Apache License, Version 2.0.
-/
module

public import Erdos672Cubes.Main

/-!
# Erdős Problem 672 for cubes, `39 ≤ k ≤ 44`: proofs

The proof development is in `Erdos672Cubes/`. `Erdos672Cubes/Main.lean` proves
`Erdos672Proof.erdos_672_cubes` and `Erdos672Proof.erdos_672_cubes_formal`, and
`Erdos672Cubes/ThreeCubes.lean` proves `Erdos672Proof.threeCubesInAP`, under the same names and
statements as `Challenge.lean`. The definitions those statements use, `Set.IsAPOfLengthWith` and
`Erdos672.Erdos672With`, are in `Erdos672Cubes/Statement.lean`, copied from formal-conjectures;
`Erdos672Proof.ThreeCubesInAP` is in `Erdos672Cubes/ThreeCubes.lean`.

Comparator checks that each compared declaration here has the same type as in `Challenge.lean`,
that the definitions they use agree, and that the proofs use only `propext`, `Classical.choice`
and `Quot.sound`.
-/
