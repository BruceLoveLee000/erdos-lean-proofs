/-
Copyright 2026 Bruce Lee.
Released under the Apache License, Version 2.0.
-/
module

public import ErdosProofs.Erdos672.CubeExtend

@[expose] public section
/-! Cubic synchronization in lengths 39 through 44. -/
open APSieve Finset
namespace CubeScan

def Project (q g k : ℕ) (A : ℕ → ℕ → ZMod 3) : Prop := Shape k (χ q g) (weight k A (χ q g))

def Partial (k : ℕ) (A : ℕ → ℕ → ZMod 3) : Prop :=
  ∃ j, (j < k ∨ j = 44) ∧ ∀ p : ℕ, p.Prime → p < k →
    p ≠ 17 → p ≠ 31 → p ≠ 13 → p ≠ 23 → MatchAt k A j p

def Core : Prop := ∀ (k : ℕ) (A : ℕ → ℕ → ZMod 3), 39 ≤ k → k ≤ 44 → Columns k 3 A →
  Project 1873 114 k A → Project 163 104 k A → Project 373 284 k A → Partial k A

set_option maxRecDepth 4096 in
theorem complete {k : ℕ} {A : ℕ → ℕ → ZMod 3} (lo : 39 ≤ k) (hi : k ≤ 44)
    (hc : Columns k 3 A) (h : Partial k A)
    (s : Project 103 46 k A) (t : Project 193 84 k A) (u : Project 61 47 k A)
    (v : Project 67 37 k A) : Synchronized k 3 A := by
  obtain ⟨j,hj,hm⟩ := h
  have a : MatchAt k A j 17 := by
    apply extend good103 check103 lo hi (by decide) (by decide) (by omega) (by decide +kernel) hc s hj
    intro r hr hrk hn hx
    apply hm r hr hrk hn <;> rintro rfl <;> exact hx (by decide +kernel)
  have b : MatchAt k A j 31 := by
    apply extend good193 check193 lo hi (by decide) (by decide) (by omega) (by decide +kernel) hc t hj
    intro r hr hrk hn hx
    by_cases e : r = 17
    · exact e.symm ▸ a
    apply hm r hr hrk e hn <;> rintro rfl <;> exact hx (by decide +kernel)
  have c : MatchAt k A j 13 := by
    apply extend good61 check61 lo hi (by decide) (by decide) (by omega) (by decide +kernel) hc u hj
    intro r hr hrk hn hx
    by_cases e : r = 17
    · exact e.symm ▸ a
    by_cases f : r = 31
    · exact f.symm ▸ b
    apply hm r hr hrk e f hn
    rintro rfl
    exact hx (by decide +kernel)
  have allBut (r : ℕ) (hr : r.Prime) (hrk : r < k) (hn : r ≠ 23) : MatchAt k A j r := by
    by_cases e : r = 17
    · exact e.symm ▸ a
    by_cases f : r = 31
    · exact f.symm ▸ b
    by_cases g : r = 13
    · exact g.symm ▸ c
    exact hm r hr hrk e f g hn
  have d : MatchAt k A j 23 :=
    extend good67 check67 lo hi (by decide) (by decide) (by omega) (by decide +kernel) hc v hj
      (fun r hr hrk hn _ => allBut r hr hrk hn)
  have all (r : ℕ) (hr : r.Prime) (hrk : r < k) : MatchAt k A j r := by
    by_cases e : r = 23
    · exact e.symm ▸ d
    exact allBut r hr hrk e
  rcases hj with hj|rfl
  · right
    refine ⟨j,hj,fun p hp hpk i hik hij => ?_⟩
    simpa [entry,show j ≠ 44 by omega] using all p hp hpk i hik hij
  · left
    intro p hp hpk i hik
    simpa [entry] using all p hp hpk i hik (by omega)

theorem diagonal (core : Core) (k : ℕ) (lo : 39 ≤ k) (hi : k ≤ 44) :
    DiagonalTest k 3 {1873,163,373,103,193,61,67} := by
  intro A ha
  have proj (q g : ℕ) (h : Good q g) (mem : q ∈ ({1873,163,373,103,193,61,67} : Finset ℕ)) :
      Project q g k A := ha.2 q mem h.prime _ h.log
  exact complete lo hi ha.1 (core k A lo hi ha.1 (proj _ _ good1873 (by decide))
    (proj _ _ good163 (by decide)) (proj _ _ good373 (by decide)))
    (proj _ _ good103 (by decide)) (proj _ _ good193 (by decide))
    (proj _ _ good61 (by decide)) (proj _ _ good67 (by decide))

theorem reduction (h : Rigid 3 ∧ Core) : ∀ k n d q : ℕ, 39 ≤ k → k ≤ 44 → 0 < n → 0 < d →
    Nat.Coprime n d → (∏ i ∈ range k, (n + i*d)) ≠ q ^ 3 := by
  intro k n d q lo hi hn hd hg
  exact ((diagonal h.2 k lo hi).cover (by omega)).excludes (by omega) (by decide) h.1 n d q hn hd hg
end CubeScan
