/-
Copyright 2026 Bruce Lee.
Released under the Apache License, Version 2.0.
-/
module

public import Erdos672Cubes.CubeChar
/-! Synchronization extends across an isolated prime column. -/

@[expose] public section

open Finset
namespace APSieve
variable {k l : ℕ} {A : ℕ → ℕ → ZMod l}

/-- Bounded integer representatives allow weight evaluation without knowing any lift. -/
lemma weight_rep {Q i t : ℕ} [Fact Q.Prime] {χ : ZMod Q → ZMod l} (hl : LogLaw χ)
    (ht : t < k) (hne : (t : ZMod Q) ≠ 0)
    (hm : ∀ p : ℕ, p.Prime → p < k → A p i = (t.factorization p : ℕ)) :
    weight k A χ i = χ t := by
  have nt : t ≠ 0 := by rintro rfl; simp at hne
  rw [hl.factor hne]
  symm
  unfold weight
  apply sum_subset_zero_on_sdiff
  · intro p hp
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_dvd (Nat.pos_of_ne_zero nt) hd).trans_lt ht),hpr⟩
  · intro p hp
    obtain ⟨hp',hn⟩ := mem_sdiff.mp hp
    obtain ⟨hr,hpr⟩ := mem_filter.mp hp'
    have hd : ¬p ∣ t := fun h => hn (Nat.mem_primeFactors.mpr ⟨hpr,h,nt⟩)
    rw [hm p hpr (mem_range.mp hr), Nat.factorization_eq_zero_of_not_dvd hd, Nat.cast_zero, zero_mul]
  · intro p hp
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    rw [hm p hpr ((Nat.le_of_dvd (Nat.pos_of_ne_zero nt) hd).trans_lt ht)]

/-- Character tests trivial on sign necessarily preserve all synchronized patterns. -/
theorem Synchronized.pass {Q : ℕ} (hp : Q.Prime) {χ : ZMod Q → ZMod l}
    (hl : LogLaw χ) (hs : χ (-1) = 0) (hc : Columns k l A) (h : Synchronized k l A) :
    Shape k χ (weight k A χ) := by
  let : Fact Q.Prime := ⟨hp⟩
  refine ⟨hc.weight_sum χ, ?_⟩
  rcases h with hz|⟨j,hj,hm⟩
  · left
    refine ⟨0,fun i hi => sum_eq_zero fun p h => ?_⟩
    obtain ⟨hr,hp'⟩ := mem_filter.mp h
    rw [hz p hp' (mem_range.mp hr) i hi, zero_mul]
  · right
    refine ⟨0,j,fun i hi hne => ?_⟩
    have hn : i ≠ j := fun e => hne (congrArg Nat.cast e)
    have dist : Nat.dist i j < k := by unfold Nat.dist; omega
    have he : ((Nat.dist i j : ℕ) : ZMod Q) = (i : ZMod Q) - j ∨
        ((Nat.dist i j : ℕ) : ZMod Q) = -1 * ((i : ZMod Q) - j) := by
      rcases le_total i j with hh|hh
      · right
        rw [Nat.dist_eq_sub_of_le hh, Nat.cast_sub hh]
        ring
      · left
        rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hh, Nat.cast_sub hh]
    have ne : ((Nat.dist i j : ℕ) : ZMod Q) ≠ 0 := by
      rcases he with h'|h' <;> rw [h']
      · exact sub_ne_zero.mpr hne
      · exact mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (sub_ne_zero.mpr hne)
    rw [weight_rep hl dist ne (fun p hpr hpk => hm p hpr hpk i hi hn), zero_add]
    rcases he with h'|h'
    · rw [h']
    · rw [h', hl _ _ (neg_ne_zero.mpr one_ne_zero) (sub_ne_zero.mpr hne), hs, zero_add]

end APSieve

open APSieve
namespace CubeScan
variable {k p i j q g : ℕ} {A : ℕ → ℕ → ZMod 3}

/-- Sentinel 44 means zero, independently of the length. -/
def entry (j p i : ℕ) : ZMod 3 :=
  if j = 44 then 0 else ((Nat.dist i j).factorization p : ℕ)

def MatchAt (k : ℕ) (A : ℕ → ℕ → ZMod 3) (j p : ℕ) : Prop :=
  ∀ i < k, i ≠ j → A p i = entry j p i

lemma model (h : Good q g) (hk : k ≤ 44) (hj : j < k ∨ j = 44)
    (hi : i < k) (hne : i ≠ j) :
    weight k (entry j) (χ q g) i = word q g (if j = 44 then q else j) i := by
  have : Fact q.Prime := ⟨h.prime⟩
  by_cases he : j = 44
  · simp [weight,word,entry,he]
  have ht : Nat.dist i j < k := by unfold Nat.dist; omega
  have hn : 0 < Nat.dist i j := by unfold Nat.dist; omega
  have hz : ((Nat.dist i j : ℕ) : ZMod q) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun d => by have := Nat.le_of_dvd hn d; have := h.big; omega
  rw [weight_rep h.log ht hz (fun p _ _ => by simp [entry,he]), ite_eq_right he, word,
      ite_eq_right (show j ≠ q by have := h.big; omega)]
  rcases le_total i j with hh|hh
  · have eq : ((Nat.dist i j : ℕ) : ZMod q) = -1 * ((i : ZMod q) - j) := by
      rw [Nat.dist_eq_sub_of_le hh,Nat.cast_sub hh]; ring
    rw [eq] at hz ⊢
    rw [h.log _ _ (by simp) (mul_ne_zero_iff.mp hz).2, h.sign,zero_add]
  · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le hh,Nat.cast_sub hh]

lemma match_iff (h : Good q g) (hk : k ≤ 44) (hp : p.Prime) (hpk : p < k)
    (hne : χ q g p ≠ 0) (hj : j < k ∨ j = 44)
    (hm : ∀ t : ℕ, t.Prime → t < k → t ≠ p → χ q g t ≠ 0 → MatchAt k A j t)
    (hi : i < k) (hij : i ≠ j) :
    weight k A (χ q g) i = word q g (if j = 44 then q else j) i ↔ A p i = entry j p i := by
  rw [← model h hk hj hi hij, ← sub_eq_zero]
  unfold weight
  rw [← sum_sub_distrib, sum_eq_single_of_mem p (mem_filter.mpr ⟨mem_range.mpr hpk,hp⟩)]
  · rw [← sub_mul,mul_eq_zero, or_iff_left hne, sub_eq_zero]
  · intro t ht htp
    obtain ⟨htk,htp'⟩ := mem_filter.mp ht
    by_cases e : χ q g t = 0
    · simp [e]
    rw [hm t htp' (mem_range.mp htk) htp e i hi hij,sub_self]

lemma dist_zero {a b : ℕ} (hne : ¬ a ≡ b [MOD p]) :
    (Nat.dist a b).factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  apply hne
  rcases le_total a b with h|h
  · rwa [Nat.dist_eq_sub_of_le h,← Nat.modEq_iff_dvd' h] at hd
  · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le h,← Nat.modEq_iff_dvd' h] at hd
    exact hd.symm

lemma supported (hc : Columns k 3 A) (hp : p.Prime) :
    ∃ t : ℕ, ∀ i < k, ¬ i ≡ t [MOD p] → A p i = 0 := by
  rcases (hc p hp).2 with hz | ⟨t,_,ht⟩
  · exact ⟨0,fun i hi _ => hz i hi⟩
  refine ⟨t,fun i hi he => ?_⟩
  rw [ht i hi (fun e => he (e ▸ Nat.ModEq.refl _)),dist_zero he,Nat.cast_zero]

lemma two_supports (hp : 13 ≤ p) (j t a b d : ℕ) (hab : a < b) (hbd : b < d) (hda : d < a+13) :
    ¬ ((a ≡ j [MOD p] ∨ a ≡ t [MOD p]) ∧ (b ≡ j [MOD p] ∨ b ≡ t [MOD p]) ∧
        (d ≡ j [MOD p] ∨ d ≡ t [MOD p])) := by
  have aux (x y : ℕ) (hx : a ≤ x) (hy : y ≤ d) (lt : x < y) (e : x ≡ y [MOD p]) : False := by
    have := Nat.le_of_dvd (by omega : 0 < y-x) ((Nat.modEq_iff_dvd' lt.le).mp e)
    omega
  have h1 := aux a b (by omega) (by omega) hab
  have h2 := aux b d (by omega) (by omega) hbd
  have h3 := aux a d (by omega) (by omega) (lt_trans hab hbd)
  rintro ⟨x|x,y|y,z|z⟩ <;> first | exact h1 (x.trans y.symm) | exact h2 (y.trans z.symm) | exact h3 (x.trans z.symm)

lemma extend (h : Good q g) (hs : check q g = true) (lo : 39 ≤ k) (hk : k ≤ 44)
    (hp : p.Prime) (hpl : 13 ≤ p) (hpk : p < k) (hne : χ q g p ≠ 0)
    (hc : Columns k 3 A) (hw : Shape k (χ q g) (weight k A (χ q g))) (hj : j < k ∨ j = 44)
    (hm : ∀ t : ℕ, t.Prime → t < k → t ≠ p → χ q g t ≠ 0 → MatchAt k A j t) : MatchAt k A j p := by
  have hq := h.big
  obtain ⟨z,hz,c,hw'⟩ := shape_spec h hk hw
  obtain ⟨t,ht⟩ := supported hc hp
  have hh := check_spec hs (show j ≤ 44 by omega) hz c
  have iff' := fun {i : ℕ} (hi : i < k) (hij : i ≠ j) => match_iff h hk hp hpk hne hj hm hi hij
  have equal := triple_spec h (by split <;> omega) hz hh (two_supports hpl j t)
  have eq : (if j = 44 then q else j) = z ∧ c = 0 := by
    apply equal
    intro i hi hij hiz hbad
    by_cases e : i ≡ j [MOD p]
    · exact Or.inl e
    right
    by_contra he
    apply hbad
    have hik : i < k := by omega
    have hij' : i ≠ j := by intro eq; subst i; exact e (Nat.ModEq.refl _)
    rw [← hw' i hik hiz]
    exact ((iff' hik hij').mpr (by simp [ht i hik he,entry,dist_zero e])).symm
  intro i hi hij
  apply (iff' hi hij).mp
  rw [hw' i hi (by rw [← eq.1]; split <;> omega),eq.2,zero_add,eq.1]
end CubeScan
