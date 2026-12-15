/-
Copyright 2026 Bruce Lee.
Released under the Apache License, Version 2.0.
-/
module

public import ErdosProofs.Erdos672.Sieve

@[expose] public section

/-! # Short certificates of non-liftability

The constants in a certificate concern only the small-prime array. They are
independent of the start and step of any putative lift. -/

namespace APSieve
open Finset
variable {k l n d q : ℕ} {A : ℕ → ℕ → ZMod l}

def width (l : ℕ) : ℕ := if l = 2 then 4 else 3

/-- The classical obstruction, kept explicit as an input, not assumed. -/
def Rigid (l : ℕ) : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y → (∀ s < width l, ∃ t : ℕ, x+s*y = t^l) → False

/-- Natural coordinates for a rescaling: a+s*b = C/h, u+s*v = i*C/h.
The index and scale need not be chosen simultaneously for all positions. -/
def Cert (k l : ℕ) (A : ℕ → ℕ → ZMod l) : Prop :=
  ∃ C a b u v : ℕ, 0 < C ∧ 0 < a ∧ 0 < b + v ∧
    ∀ s < width l, ∃ i h : ℕ, i < k ∧ h * (a+s*b) = C ∧ i * (a+s*b) = u+s*v ∧
      ∀ p : ℕ, p.Prime → A p i = (h.factorization p : ℕ)

lemma power_of_zero (t : ℕ) (ht : 0 < t) (hz : ∀ p : ℕ, p.Prime →
    (t.factorization p : ZMod l) = 0) : ∃ x : ℕ, t = x^l := by
  refine ⟨∏ p ∈ t.primeFactors, p^(t.factorization p / l), ?_⟩
  rw [← prod_pow]
  refine (Nat.prod_primeFactors_pow_factorization ht.ne').trans (prod_congr rfl ?_)
  intro p hp
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp (hz p (Nat.prime_of_mem_primeFactors hp))
  rw [← pow_mul, Nat.div_mul_cancel hd]

lemma clear_scale {C h w t : ℕ} (hl : 0 < l) (hC : 0 < C) (ht : 0 < t)
    (he : h*w = C) (hm : ∀ p : ℕ, p.Prime → (t.factorization p : ZMod l) = (h.factorization p : ℕ)) :
    ∃ x : ℕ, t*w*C^(l-1) = x^l := by
  have hw : 0 < w := Nat.pos_of_mul_pos_left (he.symm ▸ hC : 0 < h*w)
  have hh : 0 < h := Nat.pos_of_mul_pos_right (he.symm ▸ hC : 0 < h*w)
  apply power_of_zero _ (by positivity)
  intro p hp
  have add : (h.factorization p : ZMod l) + (w.factorization p : ZMod l) = C.factorization p := by
    rw [← he, Nat.factorization_mul hh.ne' hw.ne', Finsupp.add_apply, Nat.cast_add]
  rw [Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_mul ht.ne' hw.ne',
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul, Nat.cast_add, Nat.cast_add, Nat.cast_mul, hm p hp, add]
  rw [Nat.cast_sub hl, Nat.cast_one, ZMod.natCast_self]
  ring

/-- All positive lifts of the same certified array produce a forbidden AP. -/
theorem Cert.obstruct (hl : 0 < l) (hn : 0 < n) (hd : 0 < d) (hr : Rigid l)
    (h : Cert k l (array l n d)) : False := by
  obtain ⟨C,a,b,u,v,hC,ha,hpos,h⟩ := h
  have hstep : 0 < n*b + d*v := by
    rcases Nat.eq_zero_or_pos b with h0|h0
    · have : 0 < v := by omega
      positivity
    · positivity
  apply hr ((n*a+d*u)*C^(l-1)) ((n*b+d*v)*C^(l-1)) (by positivity) (by positivity)
  intro s hs
  obtain ⟨i,r,_,he,hi,hm⟩ := h s hs
  have e : (n+i*d)*(a+s*b)*C^(l-1) =
      (n*a+d*u)*C^(l-1) + s*((n*b+d*v)*C^(l-1)) := by
    linear_combination d*C^(l-1)*hi
  rw [← e]
  exact clear_scale hl hC (by omega) he hm

lemma width_le (l : ℕ) : width l ≤ 4 := by unfold width; split <;> decide

lemma small_match (hc : Columns k l A) {i h : ℕ} (hi : i < k) (hh : h < k)
    (hm : ∀ p : ℕ, p.Prime → p < k → A p i = (h.factorization p : ℕ)) :
    ∀ p : ℕ, p.Prime → A p i = (h.factorization p : ℕ) := by
  intro p hp
  rcases lt_or_ge p k with hpk|hpk
  · exact hm p hp hpk
  rw [hc.large hp hpk hi]
  by_cases hz : h = 0
  · simp [hz]
  have hn : ¬p ∣ h := fun hd => (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hd).not_gt (hh.trans_le hpk)
  rw [Nat.factorization_eq_zero_of_not_dvd hn, Nat.cast_zero]

lemma zero_cert (hk : 4 ≤ k) (hc : Columns k l A)
    (hz : ∀ p : ℕ, p.Prime → p < k → ∀ i < k, A p i = 0) : Cert k l A := by
  refine ⟨1,1,0,0,1,by decide,by decide,by decide,?_⟩
  intro s hs
  have hi : s < k := lt_of_lt_of_le hs ((width_le l).trans hk)
  refine ⟨s,1,hi,by simp,by simp,small_match hc hi (by omega) ?_⟩
  intro p hp hpk
  simp [hz p hp hpk s hi]

/-- Use the same four reciprocals for both parities. -/
lemma puncture_cert (hk : 24 ≤ k) (hc : Columns k l A) {j : ℕ} (hj : j < k)
    (hm : ∀ p : ℕ, p.Prime → p < k → ∀ i < k, i ≠ j →
      A p i = ((Nat.dist i j).factorization p : ℕ)) : Cert k l A := by
  have scales (s : ℕ) (hs : s < width l) : ∃ h : ℕ, 0 < h ∧ h ≤ 12 ∧ h * (1+s*1) = 12 := by
    have h4 := hs.trans_le (width_le l)
    interval_cases s
    · exact ⟨12, by decide⟩
    · exact ⟨6, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨3, by decide⟩
  by_cases hj' : j < 12
  · refine ⟨12,1,1,j+12,j,by decide,by decide,by omega,?_⟩
    intro s hs
    obtain ⟨h,hp,hle,he⟩ := scales s hs
    have hi : j+h < k := by omega
    refine ⟨j+h,h,hi,he,?_,small_match hc hi (by omega) ?_⟩
    · linear_combination he
    · intro p hpr hpk
      rw [hm p hpr hpk (j+h) hi (by omega), show Nat.dist (j+h) j = h by unfold Nat.dist; omega]
  · refine ⟨12,1,1,j-12,j,by decide,by decide,by omega,?_⟩
    intro s hs
    obtain ⟨h,hp,hle,he⟩ := scales s hs
    have hi : j-h < k := by omega
    refine ⟨j-h,h,hi,he,?_,small_match hc hi (by omega) ?_⟩
    · have e : (j-h)*(1+s*1)+12 = j+s*j := by
        calc
          _ = (j-h)*(1+s*1)+h*(1+s*1) := by rw [he]
          _ = _ := by rw [← add_mul, Nat.sub_add_cancel (by omega : h ≤ j)]; ring
      omega
    · intro p hpr hpk
      rw [hm p hpr hpk (j-h) hi (by omega), show Nat.dist (j-h) j = h by unfold Nat.dist; omega]

lemma half_cert (hk : 110 ≤ k) (hc : Columns k l A) {c : ℕ} (hc' : c < k) (ho : c % 2 = 1)
    (hm : ∀ p : ℕ, p.Prime → p < k → ∀ i < k, c < 2*i →
      A p i = ((2*i-c).factorization p : ℕ)) : Cert k l A := by
  refine ⟨105,1,2,(c+105)/2,c,by decide,by decide,by omega,?_⟩
  intro s hs
  have h4 := hs.trans_le (width_le l)
  have hh : ∃ h : ℕ, 0 < h ∧ h ≤ 105 ∧ h % 2 = 1 ∧ h*(1+s*2) = 105 := by
    interval_cases s
    · exact ⟨105, by decide⟩
    · exact ⟨35, by decide⟩
    · exact ⟨21, by decide⟩
    · exact ⟨15, by decide⟩
  obtain ⟨h,hp,hle,hodd,he⟩ := hh
  let i := (c+h)/2
  have ei : 2*i = c+h := by unfold i; omega
  have hi : i < k := by omega
  refine ⟨i,h,hi,he,?_,small_match hc hi (by omega) ?_⟩
  · have e : 2*(i*(1+s*2)) = c+105+2*(s*c) := by
      rw [← mul_assoc, ei, add_mul, he]
      ring
    omega
  · intro p hpr hpk
    rw [hm p hpr hpk i hi (by omega), show 2*i-c = h by omega]

end APSieve
