/-
Copyright 2026 Bruce Lee.
Released under the Apache License, Version 2.0.
-/
module

public import Erdos672Cubes.FinishCheck
/-! Soundness of the sparse residual test, without enumerating the 19-column. -/

@[expose] public section

namespace Joined
open Finset APSieve CubeScan Cube1873
set_option maxHeartbeats 1200000
variable {k c z p i j : ℕ} {A : ℕ → ℕ → ZMod 3} {f : ℕ → ℕ}

lemma total_eq (p j k : ℕ) : (total p j k : ZMod 3) =
    ∑ t ∈ range k, ((Nat.dist t j).factorization p : ZMod 3) := by
  induction k with
  | zero => simp [total]
  | succ k ih => rw [total,Nat.cast_add,ih,sum_range_succ,add_comm]

lemma C_eq (k p j i : ℕ) : (C k p j i : ZMod 3) = col k p j i := by
  have e : (2 : ZMod 3) = -1 := by decide
  simp only [C,col]
  split_ifs <;> simp [ZMod.natCast_mod,total_eq,e]

lemma C_inj {l : ℕ} (h : col k p j i = col k p l i) : C k p j i = C k p l i := by
  have e (a : ℕ) : C k p a i < 3 := by unfold C; split_ifs <;> omega
  rw [← C_eq,← C_eq] at h
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (e j),Nat.mod_eq_of_lt (e l)] at hv

lemma mkEach {b : ℕ → Bool} {n : ℕ} (h : ∀ i < n, b i = true) : each b n = true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [each,h n (by omega),ih (fun i hi => h i (by omega)),Bool.and_self]

lemma alone (hp : p.Prime) (h : Columns k 3 A) (hf : Named k A f)
    (hi : i < k) (hl : k-p ≤ i) (hr : i < p) : A p i = 0 := by
  obtain ⟨hj,he⟩ := hf p hp
  have aux (a : ℕ) (ha : a < k) (hn : i ≠ a) : i%p ≠ a%p := by
    intro e
    have hd := (dvd_dist i a p).mpr e
    have : 0 < Nat.dist i a := by unfold Nat.dist; omega
    have := Nat.le_of_dvd this hd
    unfold Nat.dist at *; omega
  by_cases e : i = f p
  · have hs := (h p hp).1
    rw [sum_eq_single_of_mem i (mem_range.mpr hi)] at hs
    · exact hs
    intro a ha hn
    rw [he a (mem_range.mp ha)]
    apply sparse
    rw [res,← e,ite_eq_right hi.ne]
    exact (aux a (mem_range.mp ha) (Ne.symm hn)).symm
  rw [he i hi]
  rcases hj.eq_or_lt with hj|hj
  · simp [col,hj]
  apply sparse
  rw [res,ite_eq_right hj.ne]
  exact aux _ hj e

lemma highName (hp : p.Prime) (h : Columns k 3 A) (hf : Named k A f) :
    ∃ j ≤ k, high k p j = true ∧ ∀ i < k, A p i = col k p j i := by
  obtain ⟨hj,he⟩ := hf p hp
  by_cases e : high k p (f p) = true
  · exact ⟨f p,hj,e,he⟩
  simp [high] at e
  refine ⟨k,le_rfl,by simp [high],fun i hi => ?_⟩
  rw [col,ite_eq_left rfl]
  by_cases hi' : i = f p
  · exact alone hp h hf hi (by omega) (by omega)
  rw [he i hi]
  apply sparse
  rw [res,ite_eq_right (by omega)]
  intro hu
  have hd := (dvd_dist i (f p) p).mpr hu
  have : 0 < Nat.dist i (f p) := by unfold Nat.dist; omega
  have := Nat.le_of_dvd this hd
  unfold Nat.dist at *; omega

lemma single_ok {r : ℕ → ℕ} {n b m : ℕ} (hb : b = 19 ∨ b = m)
    (hr : ∀ i < n, i ≠ z → i%19 ≠ m → r i = 0) : single z r n b = true := by
  induction n generalizing b with
  | zero => rfl
  | succ i ih =>
    rw [single]
    split
    · exact ih hb (fun j hj => hr j (by omega))
    rename_i hn
    simp at hn
    have e : i%19 = m := by by_contra hh; exact hn.2 (hr i (by omega) hn.1 hh)
    rw [Bool.and_eq_true]
    refine ⟨?_,ih (Or.inr e) (fun j hj => hr j (by omega))⟩
    simp only [Bool.or_eq_true,beq_iff_eq]; omega

def jt (z : ℕ) := if z = 1873 then 44 else z

lemma off (hi : k ≤ 44) (_hz : z < k ∨ z = 1873) (hik : i < k) : i ≠ jt z ↔ i ≠ z := by
  unfold jt; split <;> omega

lemma modelCol (hi : k ≤ 44) (hz : z < k ∨ z = 1873) (hik : i < k) (hne : i ≠ z) :
    col k p (min z k) i = entry (jt z) p i := by
  unfold col entry jt
  split_ifs <;> first | rfl | omega | (rw [min_eq_left (by omega)])

def IsFive (k z : ℕ) (A : ℕ → ℕ → ZMod 3) :=
  MatchAt k A (jt z) 2 ∧ MatchAt k A (jt z) 11 ∧ MatchAt k A (jt z) 29 ∧
  MatchAt k A (jt z) 37 ∧ MatchAt k A (jt z) 43

def AtOff (k z : ℕ) (A : ℕ → ℕ → ZMod 3) (p j : ℕ) :=
  ∀ i < k, i ≠ z → A p i = col k p j i

lemma isMatch (hi : k ≤ 44) (hz : z < k ∨ z = 1873) (e : AtOff k z A p (min z k)) :
    MatchAt k A (jt z) p := fun i hik hn =>
  (e i hik ((off hi hz hik).mp hn)).trans (modelCol hi hz hik ((off hi hz hik).mp hn))

lemma ofResult {x y t : ℕ} {r : ℕ → ℕ} (hi : k ≤ 44) (hz : z < k ∨ z = 1873)
    (hx : ∀ i < k, A 3 i = col k 3 x i) (hy : ∀ i < k, A 7 i = col k 7 y i)
    (ht : ∀ i < k, A 41 i = col k 41 t i)
    (hr : ∀ i < k, i ≠ z → (r i : ZMod 3) = A 19 i)
    (ok : IsFive k z A) (h : result k z x y t r = true) : Almost k A := by
  unfold result at h
  dsimp only at h
  rw [Bool.and_eq_true,Bool.or_eq_true] at h
  obtain ⟨h₁,h₂⟩ := h
  have main (i : ℕ) (hik : i < k) (hn : i ≠ z) : A 19 i = col k 19 (min z k) i ∧
      (A 3 i = entry (jt z) 3 i ∨ (i = 1 ∨ i = 42) ∧ i%5 ≠ jt z%5) := by
    have e := each_spec h₁ hik
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at e
    obtain ⟨he,g⟩ := e.resolve_left hn
    refine ⟨by rw [← hr i hik hn,he,C_eq],g.imp_left (fun e => ?_)⟩
    rw [hx i hik,← C_eq,e,C_eq,modelCol hi hz hik hn]
  refine ⟨jt z,by unfold jt; split <;> omega,?_,?_,?_⟩
  · intro i hik hn bad
    exact (main i hik ((off hi hz hik).mp hn)).2.resolve_left bad
  · intro match3
    have yes : each (fun i => i == z || C k 3 x i == C k 3 (min z k) i) k = true := by
      apply mkEach
      intro i hik
      rw [Bool.or_eq_true,beq_iff_eq,beq_iff_eq]
      by_cases hn : i = z
      · exact Or.inl hn
      right
      apply C_inj
      rw [← hx i hik,match3 i hik ((off hi hz hik).mpr hn),modelCol hi hz hik hn]
    have hits := h₂.resolve_left (by rw [yes]; decide)
    have both (i : ℕ) (hik : i < k) (hn : i ≠ z) :
        A 7 i = col k 7 (min z k) i ∧ A 41 i = col k 41 (min z k) i := by
      have e := each_spec hits hik
      simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at e
      obtain ⟨e₁,e₂⟩ := e.resolve_left hn
      rw [hy i hik,ht i hik,← C_eq,← C_eq k 41 t,e₁,e₂,C_eq,C_eq]; exact ⟨rfl,rfl⟩
    exact ⟨isMatch hi hz (fun i hi hn => (both i hi hn).1), isMatch hi hz (fun i hi hn => (both i hi hn).2)⟩
  intro p hp hpk a b c d e g j l
  have m : p ∈ (range 44).filter Nat.Prime := mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩
  rw [primes44] at m
  simp only [mem_insert,mem_singleton] at m
  obtain ⟨h2,h11,h29,h37,h43⟩ := ok
  have h19 : MatchAt k A (jt z) 19 := isMatch hi hz (fun i hi hn => (main i hi hn).1)
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | contradiction

lemma finish {a u v : ℕ} {ok : Bool} (hi : k ≤ 44) (h : Columns k 3 A) (hf : Named k A f)
    (hz : z < k ∨ z = 1873) (ht : Target k c z (weight k A Cube1873.χ)) (hs : shortlist k f c z)
    (ha : AtOff k z A 2 a) (hu : AtOff k z A 37 u) (hv : AtOff k z A 43 v)
    (hok : ok = true → IsFive k z A) (check : lastCheck k z a u v ok = true) : Almost k A := by
  have hz' : z ≤ 1873 := by omega
  have sc : c = 0 ∧ res k 9 (f 3) = (if z = 1873 then 9 else z%9) ∧
      (z ≠ 1873 → res k 7 (f 7) = z%7) ∧ (seed z = 19 ∨ seed z = res k 19 (f 19)) := by
    unfold shortlist Short at hs
    unfold seed
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    split_ifs <;> omega
  obtain ⟨hc,h3,h7,h19⟩ := sc
  obtain ⟨t,ht',htop,he⟩ := highName (p:=41) (by decide) h hf
  let r := R k z a u v (f 3) (f 7) t
  have hr (i : ℕ) (hik : i < k) (hn : i ≠ z) : (r i : ZMod 3) = A 19 i := by
    have q : weight k A Cube1873.χ i = c + word 1873 114 z i := ht i hik hn
    rw [hc,Nat.cast_zero,zero_add,Cube1873.χ,sparse1873 h hi hik] at q
    unfold r R
    simp only [ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,C_eq,shift_eq good1873 hz',
      ZMod.natCast_zmod_val,← ha i hik hn,← hu i hik hn,← hv i hik hn,← he i hik,
      ← (hf 3 (by decide)).2 i hik,← (hf 7 (by decide)).2 i hik,show (2 : ZMod 3) = -1 by decide]
    linear_combination -q
  have sr : single z r k (seed z) = true := by
    apply single_ok h19
    intro i hik hn hn'
    have e := hr i hik hn
    rw [(hf 19 (by decide)).2 i hik,sparse _ _ _ _ hn',ZMod.natCast_eq_zero_iff] at e
    have hl : r i < 3 := Nat.mod_lt _ (by decide)
    omega
  unfold lastCheck at check
  have e := each_spec check (Nat.lt_succ_of_le (hf 3 (by decide)).1)
  rw [Bool.or_eq_true,bne_iff_ne] at e
  have g := each_spec (e.resolve_left (not_not.mpr h3)) (Nat.lt_succ_of_le (hf 7 (by decide)).1)
  rw [Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,bne_iff_ne] at g
  have q := each_spec (g.resolve_left (fun x => x.2 (h7 x.1))) (Nat.lt_succ_of_le ht')
  change (!high k 41 t || (!single z r k (seed z) || (ok && result k z (f 3) (f 7) t r))) = true at q
  simp only [htop,sr,Bool.not_true,Bool.false_or,Bool.and_eq_true] at q
  exact ofResult hi hz (hf 3 (by decide)).2 (hf 7 (by decide)).2 he hr (hok q.1) q.2
end Joined
