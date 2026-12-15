/-
Copyright 2026 Bruce Lee.
Released under the Apache License, Version 2.0.
-/
module

public import ErdosProofs.Erdos672.Rescale

@[expose] public section

/-! # Reduction to a finite character sieve per pair of parameters -/

namespace APSieve
open Finset

/-- Only `p < k` prime and `i < k` are observable in these tests. -/
def Survives (k l : ℕ) (S : Finset ℕ) (A : ℕ → ℕ → ZMod l) : Prop :=
  Columns k l A ∧ ∀ Q ∈ S, Q.Prime → ∀ χ : ZMod Q → ZMod l, LogLaw χ →
    Shape k χ (weight k A χ)

/-- Constant or common puncture. No conditions at a puncture are needed here. -/
def Synchronized (k l : ℕ) (A : ℕ → ℕ → ZMod l) : Prop :=
  (∀ p : ℕ, p.Prime → p < k → ∀ i < k, A p i = 0) ∨
  ∃ j < k, ∀ p : ℕ, p.Prime → p < k → ∀ i < k, i ≠ j →
    A p i = ((Nat.dist i j).factorization p : ℕ)

def Cover (k l : ℕ) : Prop :=
  ∃ S : Finset ℕ, ∀ A, Survives k l S A → Cert k l A

def DiagonalTest (k l : ℕ) (S : Finset ℕ) : Prop :=
  ∀ A, Survives k l S A → Synchronized k l A

variable {k l n d q : ℕ}

theorem survives (hk : 0 < k) (hn : 0 < n) (hc : n.gcd d = 1)
    (he : (∏ i ∈ range k, (n + i*d)) = q^l) (S : Finset ℕ) : Survives k l S (array l n d) := by
  have ha := columns hk hn hc he
  exact ⟨ha, fun _ _ hp _ hl => passes ha hc hp hl⟩

theorem DiagonalTest.cover {S : Finset ℕ} (h : DiagonalTest k l S) (hk : 24 ≤ k) : Cover k l := by
  refine ⟨S, fun A ha => ?_⟩
  rcases h A ha with hz|⟨j,hj,hm⟩
  · exact zero_cert (by omega) ha.1 hz
  · exact puncture_cert hk ha.1 hj hm

def Excluded (k l : ℕ) : Prop := ∀ n d q : ℕ, 0 < n → 0 < d → n.gcd d = 1 →
  (∏ i ∈ range k, (n + i*d)) ≠ q^l

theorem Cover.excludes (h : Cover k l) (hk : 0 < k) (hl : 0 < l) (hr : Rigid l) : Excluded k l := by
  obtain ⟨S,hS⟩ := h
  intro n d q hn hd hc he
  exact Cert.obstruct hl hn hd hr (hS _ (survives hk hn hc he S))

theorem test35 (h : DiagonalTest 35 7 {1303,1093,379,43}) (hr : Rigid 7) : Excluded 35 7 :=
  (h.cover (by decide)).excludes (by decide) (by decide) hr

theorem test39 (h : DiagonalTest 39 3 {1873,1699,163,241,211,67,43}) (hr : Rigid 3) : Excluded 39 3 :=
  (h.cover (by decide)).excludes (by decide) (by decide) hr

/-- Prior results from step 2, as explicit hypotheses. -/
def ClassicalInputs : Prop :=
  (∀ l : ℕ, l.Prime → Rigid l) ∧
  ∀ k l : ℕ, 4 ≤ k → l.Prime → (k < 35 ∨ l = 2 ∧ k < 110) → Excluded k l

/-- The outstanding uniform sieve problem. -/
def UniformCover : Prop :=
  ∀ k l : ℕ, 35 ≤ k → l.Prime → (l = 2 → 110 ≤ k) → Cover k l

theorem exclude_all (h : ClassicalInputs) (hU : UniformCover) (hk : 4 ≤ k) (hl : l.Prime) :
    Excluded k l := by
  by_cases hb : k < 35 ∨ l = 2 ∧ k < 110
  · exact h.2 k l hk hl hb
  have hkl : l = 2 → 110 ≤ k := by omega
  exact (hU k l (by omega) hl hkl).excludes (by omega) hl.pos (h.1 l hl)

end APSieve

