/-
Copyright 2026 Bruce Lee.
Released under the Apache License, Version 2.0.
-/
module

public import ErdosProofs.Erdos672.Five
public import ErdosProofs.Erdos672.Center

@[expose] public section
/-! Sparse formulas for the remaining cubic tests. -/
open Finset APSieve
namespace CubeScan
variable {k i : ℕ} {A : ℕ → ℕ → ZMod 3}

lemma pad (hc : Columns k 3 A) (hk : k ≤ 44) (hi : i < k) {q : ℕ} (X : ZMod q → ZMod 3) :
    weight k A X i = weight 44 A X i := by
  apply sum_subset
  · exact filter_subset_filter _ (range_mono hk)
  intro p hp hn
  have hpr := (mem_filter.mp hp).2
  have hpk : k ≤ p := le_of_not_gt fun h => hn (mem_filter.mpr ⟨mem_range.mpr h,hpr⟩)
  rw [hc.large hpr hpk hi,zero_mul]

lemma middle (hc : Columns k 3 A) (hk : k ≤ 44) (lo : 7 ≤ i) (hi : i < 37) (hik : i < k)
    {p : ℕ} (hp : p.Prime) (hpl : 37 ≤ p) : A p i = 0 := by
  exact CubicWindow.pair_zero (goal_cubic_pair_form k A hk hc p hp (by omega)) hik
    (by omega) (by omega)

lemma primes44 : (range 44).filter Nat.Prime = {2,3,5,7,11,13,17,19,23,29,31,37,41,43} := by
  decide +kernel

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

lemma sparse1873 (hc : Columns k 3 A) (hk : k ≤ 44) (hi : i < k) :
    weight k A (χ 1873 114) i = A 2 i + A 3 i - A 7 i + A 19 i - A 37 i - A 41 i - A 43 i := by
  rw [pad hc hk hi,weight,primes44]
  simp only [sum_insert (by decide : (2 : ℕ) ∉ ({3,5,7,11,13,17,19,23,29,31,37,41,43} : Finset ℕ))]
  simp only [sum_insert (by decide : (3 : ℕ) ∉ ({5,7,11,13,17,19,23,29,31,37,41,43} : Finset ℕ))]
  rw [sum_insert (by decide : (5 : ℕ) ∉ ({7,11,13,17,19,23,29,31,37,41,43} : Finset ℕ))]
  rw [sum_insert (by decide : (7 : ℕ) ∉ ({11,13,17,19,23,29,31,37,41,43} : Finset ℕ))]
  rw [sum_insert (by decide : (11 : ℕ) ∉ ({13,17,19,23,29,31,37,41,43} : Finset ℕ))]
  rw [sum_insert (by decide : (13 : ℕ) ∉ ({17,19,23,29,31,37,41,43} : Finset ℕ))]
  rw [sum_insert (by decide : (17 : ℕ) ∉ ({19,23,29,31,37,41,43} : Finset ℕ))]
  rw [sum_insert (by decide : (19 : ℕ) ∉ ({23,29,31,37,41,43} : Finset ℕ))]
  rw [sum_insert (by decide : (23 : ℕ) ∉ ({29,31,37,41,43} : Finset ℕ))]
  rw [sum_insert (by decide : (29 : ℕ) ∉ ({31,37,41,43} : Finset ℕ))]
  rw [sum_insert (by decide : (31 : ℕ) ∉ ({37,41,43} : Finset ℕ))]
  rw [sum_insert (by decide : (37 : ℕ) ∉ ({41,43} : Finset ℕ))]
  rw [sum_insert (by decide : (41 : ℕ) ∉ ({43} : Finset ℕ))]
  rw [sum_singleton]
  rw [show χ 1873 114 (↑(2 : ℕ)) = 1 by decide +kernel]
  rw [show χ 1873 114 (↑(3 : ℕ)) = 1 by decide +kernel]
  rw [show χ 1873 114 (↑(5 : ℕ)) = 0 by decide +kernel]
  rw [show χ 1873 114 (↑(7 : ℕ)) = -1 by decide +kernel]
  rw [show χ 1873 114 (↑(11 : ℕ)) = 0 by decide +kernel]
  rw [show χ 1873 114 (↑(13 : ℕ)) = 0 by decide +kernel]
  rw [show χ 1873 114 (↑(17 : ℕ)) = 0 by decide +kernel]
  rw [show χ 1873 114 (↑(19 : ℕ)) = 1 by decide +kernel]
  rw [show χ 1873 114 (↑(23 : ℕ)) = 0 by decide +kernel]
  rw [show χ 1873 114 (↑(29 : ℕ)) = 0 by decide +kernel]
  rw [show χ 1873 114 (↑(31 : ℕ)) = 0 by decide +kernel]
  rw [show χ 1873 114 (↑(37 : ℕ)) = -1 by decide +kernel]
  rw [show χ 1873 114 (↑(41 : ℕ)) = -1 by decide +kernel]
  rw [show χ 1873 114 (↑(43 : ℕ)) = -1 by decide +kernel]
  ring

lemma sparse163 (hc : Columns k 3 A) (hk : k ≤ 44) (hi : i < k) :
    weight k A (χ 163 104) i = A 2 i - A 3 i + A 7 i - A 11 i - A 19 i - A 29 i + A 41 i - A 43 i := by
  rw [pad hc hk hi,weight,primes44]
  simp only [sum_insert (by decide : (2 : ℕ) ∉ ({3,5,7,11,13,17,19,23,29,31,37,41,43} : Finset ℕ))]
  simp only [sum_insert (by decide : (3 : ℕ) ∉ ({5,7,11,13,17,19,23,29,31,37,41,43} : Finset ℕ))]
  rw [sum_insert (by decide : (5 : ℕ) ∉ ({7,11,13,17,19,23,29,31,37,41,43} : Finset ℕ))]
  rw [sum_insert (by decide : (7 : ℕ) ∉ ({11,13,17,19,23,29,31,37,41,43} : Finset ℕ))]
  rw [sum_insert (by decide : (11 : ℕ) ∉ ({13,17,19,23,29,31,37,41,43} : Finset ℕ))]
  rw [sum_insert (by decide : (13 : ℕ) ∉ ({17,19,23,29,31,37,41,43} : Finset ℕ))]
  rw [sum_insert (by decide : (17 : ℕ) ∉ ({19,23,29,31,37,41,43} : Finset ℕ))]
  rw [sum_insert (by decide : (19 : ℕ) ∉ ({23,29,31,37,41,43} : Finset ℕ))]
  rw [sum_insert (by decide : (23 : ℕ) ∉ ({29,31,37,41,43} : Finset ℕ))]
  rw [sum_insert (by decide : (29 : ℕ) ∉ ({31,37,41,43} : Finset ℕ))]
  rw [sum_insert (by decide : (31 : ℕ) ∉ ({37,41,43} : Finset ℕ))]
  rw [sum_insert (by decide : (37 : ℕ) ∉ ({41,43} : Finset ℕ))]
  rw [sum_insert (by decide : (41 : ℕ) ∉ ({43} : Finset ℕ))]
  rw [sum_singleton]
  rw [show χ 163 104 (↑(2 : ℕ)) = 1 by decide +kernel]
  rw [show χ 163 104 (↑(3 : ℕ)) = -1 by decide +kernel]
  rw [show χ 163 104 (↑(5 : ℕ)) = 0 by decide +kernel]
  rw [show χ 163 104 (↑(7 : ℕ)) = 1 by decide +kernel]
  rw [show χ 163 104 (↑(11 : ℕ)) = -1 by decide +kernel]
  rw [show χ 163 104 (↑(13 : ℕ)) = 0 by decide +kernel]
  rw [show χ 163 104 (↑(17 : ℕ)) = 0 by decide +kernel]
  rw [show χ 163 104 (↑(19 : ℕ)) = -1 by decide +kernel]
  rw [show χ 163 104 (↑(23 : ℕ)) = 0 by decide +kernel]
  rw [show χ 163 104 (↑(29 : ℕ)) = -1 by decide +kernel]
  rw [show χ 163 104 (↑(31 : ℕ)) = 0 by decide +kernel]
  rw [show χ 163 104 (↑(37 : ℕ)) = 0 by decide +kernel]
  rw [show χ 163 104 (↑(41 : ℕ)) = 1 by decide +kernel]
  rw [show χ 163 104 (↑(43 : ℕ)) = -1 by decide +kernel]
  ring

lemma middle1873 (hc : Columns k 3 A) (lo : 39 ≤ k) (hi : k ≤ 44) (hl : 7 ≤ i) (hu : i < 37) :
    weight k A (χ 1873 114) i = A 2 i + A 3 i - A 7 i + A 19 i := by
  have hik : i < k := by omega
  rw [sparse1873 hc hi hik,middle hc hi hl hu hik (p := 37) (by decide) le_rfl,
    middle hc hi hl hu hik (p := 41) (by decide) (by decide),
    middle hc hi hl hu hik (p := 43) (by decide) (by decide)]
  simp
end CubeScan
