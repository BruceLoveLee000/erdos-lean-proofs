module

import ErdosProofs.Erdos672.Main

/-!
# Axiom check for Problem 672

Building this module prints the axioms that each theorem depends on. Each should list only
`propext`, `Classical.choice` and `Quot.sound`. The classical theorem on three cubes in arithmetic
progression is proved in `ThreeCubes.lean` (`threeCubesInAP`), so `erdos_672_cubes` and
`erdos_672_cubes_formal` are unconditional.
-/

#print axioms Erdos672Proof.threeCubesInAP
#print axioms Erdos672Proof.erdos_672_cubes
#print axioms Erdos672Proof.erdos_672_cubes_formal
#print axioms Erdos672Proof.cubes_39_44
#print axioms Erdos672Proof.erdos_672_cubes_39_44
