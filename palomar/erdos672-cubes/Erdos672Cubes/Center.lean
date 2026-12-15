/-
Copyright 2026 Bruce Lee.
Released under the Apache License, Version 2.0.
-/
module

public import Erdos672Cubes.Sieve

/-! Exact center recovery and the two-site form of large cubic columns. -/

@[expose] public section

open Finset

namespace APSieve

lemma recoverCenter {k l p j : ℕ} {X : ℕ → ZMod l} (hj : j < k)
    (hs : ∑ i ∈ range k, X i = 0)
    (hoff : ∀ i < k, i ≠ j → X i = ((Nat.dist i j).factorization p : ZMod l)) :
    X j = - ∑ i ∈ range k, ((Nat.dist i j).factorization p : ZMod l) := by
  let D (i : ℕ) := ((Nat.dist i j).factorization p : ZMod l)
  have he : ∑ i ∈ range k, (X i - D i) = X j - D j := by
    apply sum_eq_single_of_mem j (mem_range.mpr hj)
    exact fun i hi hne => sub_eq_zero.mpr (hoff i (mem_range.mp hi) hne)
  have hz : D j = 0 := by simp [D, Nat.dist]
  rw [sum_sub_distrib, hs, zero_sub, hz, sub_zero] at he
  exact he.symm

lemma Columns.centerForm {k l : ℕ} {A : ℕ → ℕ → ZMod l} (h : Columns k l A)
    (p : ℕ) (hp : p.Prime) :
    ∃ j ≤ k, ∀ i < k, A p i = if j = k then 0 else if i = j then
      - ∑ t ∈ range k, ((Nat.dist t j).factorization p : ZMod l)
    else ((Nat.dist i j).factorization p : ZMod l) := by
  obtain ⟨hs, hz | ⟨j,hj,hoff⟩⟩ := h p hp
  · exact ⟨k, le_rfl, fun i hi => by rw [ite_eq_left rfl, hz i hi]⟩
  refine ⟨j,hj.le,fun i hi => ?_⟩
  rw [ite_eq_right hj.ne]
  split_ifs with hij
  · subst i
    exact recoverCenter hj hs hoff
  · exact hoff i hi hij

end APSieve

theorem goal_cubic_center_form : ∀ (k : ℕ) (A : ℕ → ℕ → ZMod 3), APSieve.Columns k 3 A →
    ∀ p : ℕ, p.Prime → ∃ j ≤ k, ∀ i < k, A p i = if j = k then 0 else if i = j then
      - ∑ t ∈ range k, ((Nat.dist t j).factorization p : ZMod 3)
    else ((Nat.dist i j).factorization p : ZMod 3) := fun _ _ h => h.centerForm

namespace CubicWindow

abbrev Pair (k p : ℕ) (X : ℕ → ZMod 3) : Prop :=
  ∃ (a : ℕ) (u : ZMod 3), ((a = 0 ∧ u = 0) ∨ a + p < k) ∧
    ∀ i < k, X i = if i = a then u else if i = a + p then -u else 0

lemma pair_of_support {k p a : ℕ} {X : ℕ → ZMod 3} (hp : 0 < p) (ha : a < k)
    (hs : ∑ i ∈ range k, X i = 0)
    (hoff : ∀ i < k, i ≠ a → i ≠ a+p → X i = 0) : Pair k p X := by
  by_cases he : a + p < k
  · have hsum : X a + X (a+p) = 0 := by
      rw [← add_sum_erase _ _ (mem_range.mpr ha)] at hs
      rw [sum_eq_single_of_mem (a+p) (mem_erase.mpr ⟨by omega,mem_range.mpr he⟩)
        (fun i hi => hoff i (mem_range.mp (mem_erase.mp hi).2) (mem_erase.mp hi).1)] at hs
      exact hs
    refine ⟨a,X a,Or.inr he,fun i hi => ?_⟩
    split_ifs with h h'
    · rw [h]
    · rw [h']; exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hsum)
    · exact hoff _ hi h h'
  · have hz (i) (hi : i < k) (hne : i ≠ a) := hoff i hi hne (by omega)
    rw [sum_eq_single_of_mem a (mem_range.mpr ha) (fun i hi => hz i (mem_range.mp hi))] at hs
    refine ⟨0,0,Or.inl ⟨rfl,rfl⟩,fun i hi => ?_⟩
    simp only [neg_zero,ite_self]
    by_cases hi' : i = a
    · exact hi' ▸ hs
    · exact hz _ hi hi'

lemma pair_zero {k p i : ℕ} {X : ℕ → ZMod 3} (h : Pair k p X)
    (hi : i < k) (hl : k-p ≤ i) (hr : i < p) : X i = 0 := by
  obtain ⟨a,u,ha,he⟩ := h
  rw [he i hi]
  rcases ha with ⟨_,rfl⟩|ha
  · simp
  · rw [ite_eq_right (by omega),ite_eq_right (by omega)]

end CubicWindow

open CubicWindow

theorem goal_cubic_pair_form : ∀ (k : ℕ) (A : ℕ → ℕ → ZMod 3), k ≤ 44 →
    APSieve.Columns k 3 A → ∀ p : ℕ, p.Prime → 31 ≤ p → Pair k p (A p) := by
  intro k A hk h p hp hp31
  obtain ⟨hs,hz|⟨j,hj,hoff⟩⟩ := h p hp
  · exact ⟨0,0,Or.inl ⟨rfl,rfl⟩,fun i hi => by simp [hz i hi]⟩
  have aux (i : ℕ) (hi : i < k) (hne : i ≠ j) (h₁ : i+p ≠ j) (h₂ : i ≠ j+p) : A p i = 0 := by
    rw [hoff i hi hne, Nat.factorization_eq_zero_of_not_dvd, Nat.cast_zero]
    rintro ⟨b,hb⟩
    unfold Nat.dist at hb
    rcases b with _|_|b
    · simp at hb; omega
    · simp at hb; omega
    · rw [Nat.mul_succ,Nat.mul_succ] at hb; omega
  by_cases hle : p ≤ j
  · apply pair_of_support (a := j-p) hp.pos (by omega) hs
    exact fun i hi h₁ h₂ => aux i hi (by omega) (by omega) (by omega)
  · apply pair_of_support hp.pos hj hs
    exact fun i hi h₁ h₂ => aux i hi h₁ (by omega) h₂
