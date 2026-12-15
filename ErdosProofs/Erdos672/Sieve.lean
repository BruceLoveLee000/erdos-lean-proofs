/-
Copyright 2026 Bruce Lee.
Released under the Apache License, Version 2.0.
-/
module

public import FormalConjectures.ErdosProblems.«672»

@[expose] public section

/-! # Finite column constraints for primitive products in progression -/

namespace APSieve
open Finset

variable {k l n d q p i j : ℕ}

/-- One entry for each prime and index. -/
def array (l n d p i : ℕ) : ZMod l := ((n + i*d).factorization p : ℕ)

/-- A column is determined by its off-center entries and the zero-sum rule. -/
def Columns (k l : ℕ) (A : ℕ → ℕ → ZMod l) : Prop :=
  ∀ p : ℕ, p.Prime → (∑ i ∈ range k, A p i) = 0 ∧
    ((∀ i < k, A p i = 0) ∨
      ∃ j < k, ∀ i < k, i ≠ j → A p i = ((Nat.dist i j).factorization p : ℕ))

lemma column_sum (hn : 0 < n) (he : (∏ i ∈ range k, (n + i*d)) = q^l) (p : ℕ) :
    (∑ i ∈ range k, array l n d p i) = 0 := by
  unfold array
  rw [← Nat.cast_sum, ← Nat.factorization_prod_apply (g := fun i => n+i*d)
    (fun _ _ => by dsimp; omega), he, Nat.factorization_pow]
  simp

lemma hit (n d b : ℕ) (hb : 0 < b) (hc : Nat.Coprime d b) :
    ∃ i < b, b ∣ n + i*d := by
  let : NeZero b := ⟨hb.ne'⟩
  let u := ZMod.unitOfCoprime d hc
  let z : ZMod b := -(n : ZMod b) * ↑(u⁻¹)
  refine ⟨z.val, ZMod.val_lt z, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  change (n : ZMod b) + (-(n : ZMod b) * ↑(u⁻¹)) * ↑u = 0
  rw [mul_assoc, Units.inv_mul, mul_one, add_neg_cancel]

lemma dist_dvd_iff {b : ℕ} (hd : Nat.Coprime b d) (hj : b ∣ n+j*d) :
    b ∣ n+i*d ↔ b ∣ Nat.dist i j := by
  have mul : b ∣ Nat.dist i j * d ↔ b ∣ Nat.dist i j :=
    ⟨hd.dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h _⟩
  rw [← mul]
  rcases le_total i j with h|h
  · rw [Nat.dist_eq_sub_of_le h, Nat.sub_mul]
    have hle := Nat.mul_le_mul_right d h
    constructor
    · intro hi
      have hsub := Nat.dvd_sub hj hi
      rwa [show n + j*d - (n+i*d) = j*d-i*d by omega] at hsub
    · intro hi
      have eq : n+i*d+(j*d-i*d) = n+j*d := by omega
      exact (Nat.dvd_add_left hi).mp (eq.symm ▸ hj : b ∣ n+i*d+(j*d-i*d))
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h, Nat.sub_mul]
    have hle := Nat.mul_le_mul_right d h
    have eq : n+i*d = n+j*d+(i*d-j*d) := by omega
    rw [eq, Nat.dvd_add_right hj]

lemma max_column (hn : 0 < n) (hp : p.Prime) (hd : Nat.Coprime p d) (hj : j < k)
    (hm : ∀ i < k, (n+i*d).factorization p ≤ (n+j*d).factorization p)
    (hi : i < k) (hne : i ≠ j) :
    (n+i*d).factorization p = (Nat.dist i j).factorization p := by
  let a := (n+j*d).factorization p
  have hbound : k < p^(a+1) := by
    by_contra! bad
    obtain ⟨r,hr,hr'⟩ := hit n d _ (pow_pos hp.pos (a+1)) (hd.symm.pow_right _)
    have hh := (hp.pow_dvd_iff_le_factorization (by omega)).mp hr'
    exact Nat.not_succ_le_self a (hh.trans (hm r (hr.trans_le bad)))
  have dist : 0 < Nat.dist i j ∧ Nat.dist i j < k := by unfold Nat.dist; omega
  have hs : (Nat.dist i j).factorization p ≤ a := by
    by_contra! hh
    exact (dist.2.trans hbound).not_ge (Nat.le_of_dvd dist.1
      ((hp.pow_dvd_iff_le_factorization dist.1.ne').mpr hh))
  have hiff (b : ℕ) (hb : b ≤ a) :
      b ≤ (n+i*d).factorization p ↔ b ≤ (Nat.dist i j).factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization (by omega : n+i*d ≠ 0),
        ← hp.pow_dvd_iff_le_factorization dist.1.ne']
    exact dist_dvd_iff (hd.pow_left _) ((hp.pow_dvd_iff_le_factorization (by omega)).mpr hb)
  exact le_antisymm ((hiff _ (hm i hi)).mp le_rfl) ((hiff _ hs).mpr le_rfl)

theorem columns (hk : 0 < k) (hn : 0 < n) (hc : n.gcd d = 1)
    (he : (∏ i ∈ range k, (n + i*d)) = q^l) : Columns k l (array l n d) := by
  intro p hp
  refine ⟨column_sum hn he p, ?_⟩
  by_cases hd : p ∣ d
  · left
    intro i _
    have hnot : ¬ p ∣ n + i*d := by
      intro h
      have hpd := Nat.dvd_gcd ((Nat.dvd_add_left (dvd_mul_of_dvd_right hd i)).mp h) hd
      rw [hc] at hpd
      exact hp.not_dvd_one hpd
    simp [array, Nat.factorization_eq_zero_of_not_dvd hnot]
  · obtain ⟨j,hj,hm⟩ := exists_max_image (range k) (fun i => (n+i*d).factorization p)
      ⟨0, mem_range.mpr hk⟩
    right
    refine ⟨j, mem_range.mp hj, fun i hi hne => ?_⟩
    exact congrArg (Nat.cast : ℕ → ZMod l) (max_column hn hp (hp.coprime_iff_not_dvd.mpr hd)
      (mem_range.mp hj) (fun i h => hm i (mem_range.mpr h)) hi hne)

lemma Columns.large {A : ℕ → ℕ → ZMod l} (h : Columns k l A) (hp : p.Prime)
    (hpk : k ≤ p) (hi : i < k) : A p i = 0 := by
  obtain ⟨hs, hz|⟨j,hj,hj'⟩⟩ := h p hp
  · exact hz i hi
  have off (r : ℕ) (hr : r < k) (hne : r ≠ j) : A p r = 0 := by
    have hn : ¬ p ∣ Nat.dist r j := by
      intro hdiv
      have hh := Nat.le_of_dvd (by unfold Nat.dist; omega : 0 < Nat.dist r j) hdiv
      unfold Nat.dist at hh
      omega
    rw [hj' r hr hne, Nat.factorization_eq_zero_of_not_dvd hn, Nat.cast_zero]
  by_cases hij : i = j
  · subst i
    rwa [sum_eq_single_of_mem j (mem_range.mpr hj) (fun r hr => off r (mem_range.mp hr))] at hs
  exact off i hi hij

/-- Discrete log modulo `l`, with no prescribed value at zero. -/
def LogLaw {Q l : ℕ} (χ : ZMod Q → ZMod l) : Prop :=
  ∀ x y, x ≠ 0 → y ≠ 0 → χ (x*y) = χ x + χ y

variable {Q : ℕ} {χ : ZMod Q → ZMod l}

section
variable [Fact Q.Prime]

lemma LogLaw.one (h : LogLaw χ) : χ 1 = 0 := by
  have e := h 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at e
  exact (add_left_cancel (show χ 1 + χ 1 = χ 1 + 0 by rw [← e, add_zero]))

lemma LogLaw.pow (h : LogLaw χ) (x : ZMod Q) (hx : x ≠ 0) (a : ℕ) :
    χ (x^a) = a * χ x := by
  induction a with
  | zero => simp [h.one]
  | succ a ih => rw [pow_succ, h _ _ (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

lemma LogLaw.prod (h : LogLaw χ) (S : Finset ℕ) (f : ℕ → ZMod Q)
    (hne : (∏ i ∈ S, f i) ≠ 0) : χ (∏ i ∈ S, f i) = ∑ i ∈ S, χ (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [h.one]
  | @insert a S ha ih =>
    rw [prod_insert ha] at hne ⊢
    obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hne
    rw [sum_insert ha, h _ _ hx hy, ih hy]

lemma LogLaw.factor (h : LogLaw χ) {t : ℕ} (ht : (t : ZMod Q) ≠ 0) :
    χ (t : ZMod Q) = ∑ p ∈ t.primeFactors, (t.factorization p : ZMod l) * χ p := by
  have ht' : t ≠ 0 := by rintro rfl; simp at ht
  have e : (t : ZMod Q) = ∏ p ∈ t.primeFactors, (p : ZMod Q) ^ t.factorization p := by
    simpa only [Nat.cast_prod, Nat.cast_pow] using congrArg (Nat.cast : ℕ → ZMod Q) (Nat.prod_primeFactors_pow_factorization ht')
  have ne := e ▸ ht
  rw [e, h.prod _ _ ne]
  refine sum_congr rfl fun p hp => h.pow _ ?_ _
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun hdiv => ht ((ZMod.natCast_eq_zero_iff _ _).mpr (hdiv.trans (Nat.mem_primeFactors.mp hp).2.1))

end

/-- Observable vector, computed using only primes strictly below k. -/
def weight (k : ℕ) (A : ℕ → ℕ → ZMod l) (χ : ZMod Q → ZMod l) (i : ℕ) : ZMod l :=
  ∑ p ∈ (range k).filter Nat.Prime, A p i * χ p

lemma Columns.weight_sum {A : ℕ → ℕ → ZMod l} (h : Columns k l A) (χ : ZMod Q → ZMod l) :
    (∑ i ∈ range k, weight k A χ i) = 0 := by
  unfold weight
  rw [sum_comm]
  refine sum_eq_zero fun p hp => ?_
  rw [← sum_mul, (h p (mem_filter.mp hp).2).1, zero_mul]

lemma weight_eq [Fact Q.Prime] (h : Columns k l (array l n d)) (hl : LogLaw χ) (hi : i < k)
    (ht : (n : ZMod Q) + i*d ≠ 0) :
    weight k (array l n d) χ i = χ ((n : ZMod Q) + i*d) := by
  have ne : ((n+i*d : ℕ) : ZMod Q) ≠ 0 := by push_cast; exact ht
  have ne' : n+i*d ≠ 0 := by intro e; rw [e, Nat.cast_zero] at ne; contradiction
  rw [← Nat.cast_mul, ← Nat.cast_add, hl.factor ne]
  let S := (range k).filter Nat.Prime
  let T := (n+i*d).primeFactors
  let f := fun p : ℕ => array l n d p i * χ p
  change S.sum f = T.sum f
  trans (S ∪ T).sum f
  · apply sum_subset subset_union_left
    intro p hp hn
    have ht' := (mem_union.mp hp).resolve_left hn
    have hpr := Nat.prime_of_mem_primeFactors ht'
    have hpk : k ≤ p := le_of_not_gt fun hlt => hn (mem_filter.mpr ⟨mem_range.mpr hlt,hpr⟩)
    exact mul_eq_zero_of_left (h.large hpr hpk hi) _
  · symm
    apply sum_subset subset_union_right
    intro p hp hn
    have hpr := (mem_filter.mp ((mem_union.mp hp).resolve_right hn)).2
    have hnd : ¬ p ∣ n+i*d := fun hd => hn (Nat.mem_primeFactors.mpr ⟨hpr, hd, ne'⟩)
    simp [array, Nat.factorization_eq_zero_of_not_dvd hnd]

/-- The total fixes the entry at a possible puncture. -/
def Shape (k : ℕ) (χ : ZMod Q → ZMod l) (W : ℕ → ZMod l) : Prop :=
  (∑ i ∈ range k, W i) = 0 ∧
  ((∃ c, ∀ i < k, W i = c) ∨
    ∃ (c : ZMod l) (z : ZMod Q), ∀ i : ℕ, i < k → (i : ZMod Q) ≠ z → W i = c + χ (i-z))

theorem passes (h : Columns k l (array l n d)) (hc : n.gcd d = 1)
    (hp : Q.Prime) (hl : LogLaw χ) : Shape k χ (weight k (array l n d) χ) := by
  let : Fact Q.Prime := ⟨hp⟩
  refine ⟨h.weight_sum χ, ?_⟩
  by_cases hd : (d : ZMod Q) = 0
  · have hn : (n : ZMod Q) ≠ 0 := by
      intro he
      have hdiv := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp he)
        ((ZMod.natCast_eq_zero_iff _ _).mp hd)
      rw [hc] at hdiv
      exact hp.not_dvd_one hdiv
    left
    refine ⟨χ n, fun i hi => ?_⟩
    rw [weight_eq h hl hi (by simpa [hd] using hn), hd, mul_zero, add_zero]
  · right
    let z := -(n : ZMod Q) / d
    refine ⟨χ d, z, fun i hi hne => ?_⟩
    have e : (n : ZMod Q) + i*d = d * ((i : ZMod Q) - z) := by
      unfold z
      field_simp
      ring
    have h0 := mul_ne_zero hd (sub_ne_zero.mpr hne)
    rw [weight_eq h hl hi (e.symm ▸ h0), e, hl _ _ hd (sub_ne_zero.mpr hne)]

end APSieve
