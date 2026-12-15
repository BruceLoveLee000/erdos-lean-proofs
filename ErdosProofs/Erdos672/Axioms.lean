import ErdosProofs.Erdos672.Main

/-!
# Axiom check for Problem 672

Building this module prints the axioms that each theorem in `Main.lean` depends on. Each should
list only `propext`, `Classical.choice` and `Quot.sound`. The classical theorem on three cubes in
arithmetic progression is a hypothesis of the theorems (`ThreeCubesInAP`), not an axiom.
-/

#print axioms Erdos672Proof.cubes_39_44
#print axioms Erdos672Proof.erdos_672_cubes_39_44
