/-
Copyright 2026 Bruce Lee.
Released under the Apache License, Version 2.0.
-/
module

public import Erdos672Cubes.CubeMasks
public import Erdos672Cubes.Join

/-! # Soundness of the parallel discrepancy test for `CubeScan.Project 1873 114` -/

@[expose] public section

namespace Cube1873
open Finset APSieve
set_option maxHeartbeats 800000
set_option exponentiation.threshold 2000

lemma pack_bit (f : ℕ → Bool) (m t z : ℕ) :
    (pack f m t).testBit z = true ↔ z < m ∧ f (t+z) = true := by
  induction m generalizing t z with
  | zero => simp [pack]
  | succ m ih =>
    rw [pack, Nat.testBit_or, Nat.testBit_shiftLeft]
    cases z with
    | zero => cases h : f t <;> simp
    | succ z =>
      have e : (if f t then 1 else 0 : ℕ).testBit (z+1) = false := by
        cases h : f t <;> simp [Nat.testBit_succ]
      rw [e]
      simp [ih, show t+1+z = t+z.succ by omega]

lemma allN_get {f : ℕ → Bool} {n i : ℕ} (h : allN f n = true) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allN, Bool.and_eq_true] at h
    by_cases he : i = n
    · exact he.symm ▸ h.1
    exact ih h.2 (by omega)

lemma full_bit {z : ℕ} (hz : z ≤ 1873) : full.testBit z = true := by
  rw [full, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; omega

lemma dp_first {z : ℕ} (hz : z ≤ 1873) (r : ℕ → ℕ) (n : ℕ)
    (h : ∀ j < n, (r (j+7)).testBit z = true ∧ (r (j+26)).testBit z = true) :
    (dp r n).1.testBit z = true := by
  induction n with
  | zero => exact full_bit hz
  | succ n ih =>
    simp only [dp, Nat.testBit_and, Bool.and_eq_true]
    exact ⟨ih (fun j hj => h j (by omega)), h n (by omega)⟩

lemma dp_second {z : ℕ} (hz : z ≤ 1873) (r : ℕ → ℕ) (n : ℕ) (hn : n ≤ 19) (b : ℕ)
    (h : ∀ i : ℕ, 7 ≤ i → i%19 ≠ b → (r i).testBit z = true) :
    (dp r n).2.testBit z = true := by
  induction n with
  | zero => exact full_bit hz
  | succ n ih =>
    simp only [dp, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true]
    by_cases he : (n+7)%19 = b
    · left
      apply dp_first hz
      intro j hj
      exact ⟨h _ (by omega) (by omega), h _ (by omega) (by omega)⟩
    · right
      exact ⟨ih (by omega), h _ (by omega) he, h _ (by omega) (by omega)⟩

/-- Sentinels: 8,9,7,19 for absent columns, 1873 for a constant target. -/
def Short (x y c a b z : ℕ) : Prop :=
  (z ≤ 43 ∧ c = 0 ∧ x = z%8 ∧ y = z%9 ∧ a = z%7 ∧ (18 ≤ z ∧ z ≤ 25 ∨ b = z%19)) ∨
  (955 ≤ z ∧ z ≤ 961 ∧ c = 1 ∧ x = 8 ∧ y = (z-950)%9 ∧ a = (z-954)%7 ∧ b = (z-946)%19) ∨
  (z = 1873 ∧ c = 0 ∧ x = 8 ∧ y = 9)

lemma predict_bit {x y c a b z : ℕ} (h : (predict x y c a b).testBit z = true) :
    Short x y c a b z := by
  unfold predict at h
  split at h
  · rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · simp [pack_bit] at h
      left; simp_all; omega
    · split at h
      · rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
        right; right; simp_all
      · simp at h
  · split at h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, pack_bit] at h
      obtain ⟨hz,hz',h⟩ := h
      rw [show 955 + (z - 955) = z by omega] at h
      simp at h
      right; left
      simp_all
      omega
    · simp at h

lemma eliminate {x y c a b z : ℕ} (hx : x ≤ 8) (hy : y ≤ 9) (hc : c ≤ 2)
    (ha : a ≤ 7) (hb : b ≤ 19) (hz : z ≤ 1873)
    (h : ∀ i : ℕ, 7 ≤ i → i%19 ≠ b → (row x y c a i).testBit z = true) :
    Short x y c a b z := by
  have hx' := allN_get verified (show x < 9 by omega)
  unfold checkX at hx'
  have hy' := allN_get hx' (show y < 10 by omega)
  have hc' := allN_get hy' (show c < 3 by omega)
  have H := allN_get hc' (show a < 8 by omega)
  simp only [Bool.or_eq_true, beq_iff_eq] at H
  rcases H with H|H
  · have bit := dp_second hz _ 19 le_rfl b h
    rw [H] at bit
    simp at bit
  have hb' := allN_get H (show b < 20 by omega)
  simp only [beq_iff_eq] at hb'
  let r := fun i => if i%19 = b then full else row x y c a i
  have hr (i : ℕ) (hi : 7 ≤ i) : (r i).testBit z = true := by
    unfold r; split
    · exact full_bit hz
    · apply h i hi; assumption
  have hf := dp_first hz r 19 (fun j _ => ⟨hr _ (by omega), hr _ (by omega)⟩)
  have hh := congrArg (fun m : ℕ => m.testBit z) hb'
  change ((dp r 19).1 &&& predict x y c a b).testBit z = (dp r 19).1.testBit z at hh
  rw [Nat.testBit_and, hf, Bool.true_and] at hh
  exact predict_bit hh

abbrev χ := CubeScan.χ 1873 114

lemma digit_eq (t : ℕ) : (digit t : ZMod 3) = χ t := by
  have he : digit t = CubeScan.trit 1873 114 t := by
    simp only [digit, CubeScan.trit, beq_iff_eq, show 1873 / 3 = 624 by decide]
  rw [he, CubeScan.trit_eq CubeScan.good1873, ZMod.natCast_zmod_val]

lemma digit_lt (t : ℕ) : digit t < 3 := by simp only [digit]; split_ifs <;> decide

lemma row_bit {x y c a i z : ℕ} (hz : z ≤ 1873)
    (h : i ≤ 36 → i%7 ≠ a → i%8 ≠ x → i%9 ≠ y → i ≠ z →
      (trit x y c i : ZMod 3) = if z = 1873 then 0 else χ (i-z)) :
    (row x y c a i).testBit z = true := by
  unfold row
  split
  · exact full_bit hz
  rename_i he
  simp at he
  obtain ⟨⟨⟨hi,ha⟩,hx⟩,hy⟩ := he
  let v := trit x y c i
  have hv : v < 3 := Nat.mod_lt _ (by decide)
  have hv' : (v : ZMod 3).val = v := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hv]
  rw [Nat.testBit_or, Bool.or_eq_true]
  by_cases he : z = 1873
  · right
    have e : (v : ZMod 3) = 0 := (h hi ha hx hy (by omega)).trans (ite_eq_left he)
    have ev : trit x y c i = 0 := by rw [← show (trit x y c i : ZMod 3).val = trit x y c i from hv', e]; rfl
    rw [ite_eq_left (beq_iff_eq.mpr ev), Nat.testBit_two_pow, decide_eq_true_eq]; omega
  left
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight, table_eq _ hv, pack_bit,
    Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  refine ⟨⟨by omega,?_⟩,by omega⟩
  rw [zero_add, matchesAt, Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
  by_cases hiz : i = z
  · left; omega
  right
  let t := 1873-i+z
  have e : (t : ZMod 1873) = -((i : ZMod 1873)-z) := by
    unfold t
    rw [Nat.cast_add, Nat.cast_sub (by omega), ZMod.natCast_self]; ring
  have hc : (digit t : ZMod 3) = v := by
    rw [digit_eq, e, χ, CubeScan.χ, Even.neg_pow (by decide : Even (1873 / 3 : ℕ))]
    exact ((h hi ha hx hy hiz).trans (ite_eq_right he)).symm
  have heq := congrArg ZMod.val hc
  rw [hv', ZMod.val_natCast, Nat.mod_eq_of_lt (digit_lt _)] at heq
  exact heq

/-- Exact completion, with k coding the zero column (not the fixed sentinel 44 of MatchAt). -/
def col (k p j i : ℕ) : ZMod 3 :=
  if j = k then 0 else if i = j then - ∑ t ∈ range k, ((Nat.dist t j).factorization p : ZMod 3)
  else ((Nat.dist i j).factorization p : ZMod 3)

def res (k m j : ℕ) : ℕ := if j = k then m else j%m

lemma res_le (k m j : ℕ) (hm : 0 < m) : res k m j ≤ m := by
  unfold res; split
  · exact le_rfl
  exact (Nat.mod_lt _ hm).le

lemma dvd_dist (i j m : ℕ) : m ∣ Nat.dist i j ↔ i%m = j%m := by
  rcases le_total i j with h|h
  · rw [Nat.dist_eq_sub_of_le h, ← Nat.modEq_iff_dvd' h]; rfl
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h, ← Nat.modEq_iff_dvd' h, eq_comm]; rfl

lemma val_iff {i j p : ℕ} (hp : p.Prime) (h : i ≠ j) (e : ℕ) :
    e ≤ (Nat.dist i j).factorization p ↔ i%(p^e) = j%(p^e) := by
  rw [← hp.pow_dvd_iff_le_factorization (by unfold Nat.dist; omega : Nat.dist i j ≠ 0), dvd_dist]

def bitAt (x m i p : ℕ) : ℕ := if x < m && x%p == i%p then 1 else 0

lemma two (k i j : ℕ) (hi : i%8 ≠ res k 8 j) :
    col k 2 j i = ((bitAt (res k 8 j) 8 i 2 + bitAt (res k 8 j) 8 i 4 : ℕ) : ZMod 3) := by
  by_cases he : j = k
  · simp [col, res, he, bitAt]
  simp only [col, res, ite_eq_right he] at hi ⊢
  have hij : i ≠ j := by omega
  have h := val_iff Nat.prime_two hij
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  norm_num [-Nat.factorization_def] at h1 h2 h3
  rw [ite_eq_right hij]
  congr 1
  simp [bitAt, Nat.mod_lt _ (by decide : 0 < 8), Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8),
    Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8)]
  split_ifs <;> omega

lemma three (k i j : ℕ) (hi : i%9 ≠ res k 9 j) :
    col k 3 j i = (bitAt (res k 9 j) 9 i 3 : ZMod 3) := by
  by_cases he : j = k
  · simp [col, res, he, bitAt]
  simp only [col, res, ite_eq_right he] at hi ⊢
  have hij : i ≠ j := by omega
  have h := val_iff (by decide : Nat.Prime 3) hij
  have h1 := h 1
  have h2 := h 2
  norm_num [-Nat.factorization_def] at h1 h2
  rw [ite_eq_right hij]
  congr 1
  simp [bitAt, Nat.mod_lt _ (by decide : 0 < 9), Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)]
  split_ifs <;> omega

lemma sparse (k p i j : ℕ) (hi : i%p ≠ res k p j) : col k p j i = 0 := by
  by_cases he : j = k
  · simp [col, he]
  simp only [col, res, ite_eq_right he] at hi ⊢
  have hij : i ≠ j := by rintro rfl; contradiction
  rw [ite_eq_right hij, Nat.factorization_eq_zero_of_not_dvd (mt (dvd_dist i j p).mp hi), Nat.cast_zero]

variable {k : ℕ} {A : ℕ → ℕ → ZMod 3}

lemma trit_eq (x y c i : ℕ) (hc : c ≤ 2) :
    (trit x y c i : ZMod 3) = ((bitAt x 8 i 2 + bitAt x 8 i 4 : ℕ) : ZMod 3) +
      (bitAt y 9 i 3 : ZMod 3) - c := by
  change (((bitAt x 8 i 2 + bitAt x 8 i 4 + bitAt y 9 i 3 + 3 - c) % 3 : ℕ) : ZMod 3) = _
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, ZMod.natCast_self,
    add_zero]

/-- Parameter z=1873 represents a constant weight. -/
def Target (k c z : ℕ) (W : ℕ → ZMod 3) : Prop :=
  ∀ i < k, i ≠ z → W i = c + (if z = 1873 then 0 else χ (i-z))

theorem target_of_shape {W : ℕ → ZMod 3} (hu : k ≤ 44) (h : Shape k χ W) :
    ∃ c ≤ 2, ∃ z ≤ 1873, Target k c z W := by
  obtain ⟨z,hz,c,hc⟩ := CubeScan.shape_spec CubeScan.good1873 hu h
  refine ⟨c.val, Nat.le_of_lt_succ (ZMod.val_lt c),z,hz,?_⟩
  intro i hi hne
  rw [ZMod.natCast_zmod_val]
  exact hc i hi hne

theorem restrict (hk : 39 ≤ k) (hu : k ≤ 44) (h : Columns k 3 A)
    {u v s t c z : ℕ} (hx : ∀ i < k, A 2 i = col k 2 u i)
    (hy : ∀ i < k, A 3 i = col k 3 v i) (ha : ∀ i < k, A 7 i = col k 7 s i)
    (hb : ∀ i < k, A 19 i = col k 19 t i) (hc : c ≤ 2) (hz : z ≤ 1873)
    (ht : Target k c z (weight k A χ)) :
    Short (res k 8 u) (res k 9 v) c (res k 7 s) (res k 19 t) z := by
  apply eliminate (res_le _ _ _ (by decide)) (res_le _ _ _ (by decide)) hc
    (res_le _ _ _ (by decide)) (res_le _ _ _ (by decide)) hz
  intro i hi ib
  apply row_bit hz
  intro hi' ia ix iy ine
  have hik : i < k := by omega
  have eq := ht i hik ine
  rw [CubeScan.middle1873 h hk hu hi (by omega), hx i hik, hy i hik, ha i hik, hb i hik,
    two _ _ _ ix, three _ _ _ iy, sparse _ _ _ _ ia, sparse _ _ _ _ ib,
    sub_zero, add_zero] at eq
  rw [trit_eq _ _ _ _ hc, eq, add_sub_cancel_left]

/-- A bounded center name for every prime. Names need not be unique. -/
def Named (k : ℕ) (A : ℕ → ℕ → ZMod 3) (f : ℕ → ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → f p ≤ k ∧ ∀ i < k, A p i = col k p (f p) i

lemma named (h : Columns k 3 A) : ∃ f, Named k A f := by
  apply Classical.axiomOfChoice (β := fun _ : ℕ => ℕ)
    (r := fun p j => p.Prime → j ≤ k ∧ ∀ i < k, A p i = col k p j i)
  intro p
  by_cases hp : p.Prime
  · obtain ⟨j,hj,he⟩ := goal_cubic_center_form k A h p hp
    exact ⟨j,fun _ => ⟨hj,he⟩⟩
  exact ⟨k,fun hp' => False.elim (hp hp')⟩

def shortlist (k : ℕ) (f : ℕ → ℕ) (c z : ℕ) :=
  Short (res k 8 (f 2)) (res k 9 (f 3)) c (res k 7 (f 7)) (res k 19 (f 19)) z

theorem classify (hk : 39 ≤ k) (hu : k ≤ 44) (h : Columns k 3 A)
    (hχ : Shape k χ (weight k A χ)) {f : ℕ → ℕ} (hf : Named k A f) :
    ∃ c ≤ 2, ∃ z ≤ 1873, Target k c z (weight k A χ) ∧ shortlist k f c z := by
  obtain ⟨c,hc,z,hz,ht⟩ := target_of_shape hu hχ
  exact ⟨c,hc,z,hz,ht,restrict hk hu h (hf 2 (by decide)).2 (hf 3 (by decide)).2
    (hf 7 (by decide)).2 (hf 19 (by decide)).2 hc hz ht⟩

/-- `extra k` lists representative names, not restrictions on the witness `f`.
Compare all seven column values, including the center and the padded high primes. -/
def Allowed (extra : ℕ → List (ℕ → ℕ)) (k : ℕ) (A : ℕ → ℕ → ZMod 3) : Prop :=
  ∃ g : ℕ → ℕ, ((∃ j ≤ k, g = fun _ => j) ∨ g ∈ extra k) ∧
    ∀ p ∈ ({2,3,7,19,37,41,43} : Finset ℕ), g p ≤ k ∧ ∀ i < k, A p i = col k p (g p) i

/-- Remaining exact 1873 containment, for a proposed list of exceptions. -/
def Lifts (extra : ℕ → List (ℕ → ℕ)) : Prop :=
  ∀ (k : ℕ) (A : ℕ → ℕ → ZMod 3) (f : ℕ → ℕ) (c z : ℕ), 39 ≤ k → k ≤ 44 →
    Columns k 3 A → Named k A f → c ≤ 2 → z ≤ 1873 →
    Target k c z (weight k A χ) → shortlist k f c z →
    CubicWindow.Pair k 37 (A 37) → CubicWindow.Pair k 41 (A 41) →
    CubicWindow.Pair k 43 (A 43) → Allowed extra k A

/-- The second pass only sees the first projection by value, plus 11 and 29. -/
def Pass163 (extra : ℕ → List (ℕ → ℕ)) : Prop :=
  ∀ (k : ℕ) (A : ℕ → ℕ → ZMod 3), 39 ≤ k → k ≤ 44 → Columns k 3 A →
    Allowed extra k A → CubeScan.Project 163 104 k A → CubeScan.Almost k A

theorem join_of_lifts {extra : ℕ → List (ℕ → ℕ)} (lifts : Lifts extra) (pass : Pass163 extra) :
    CubeScan.Join := by
  intro k A lo hi h proj₁ proj₂
  obtain ⟨f,hf⟩ := named h
  obtain ⟨c,hc,z,hz,ht,hs⟩ := classify lo hi h proj₁ hf
  have pair := goal_cubic_pair_form k A hi h
  exact pass k A lo hi h (lifts k A f c z lo hi h hf hc hz ht hs
    (pair 37 (by decide) (by decide)) (pair 41 (by decide) (by decide))
    (pair 43 (by decide) (by decide))) proj₂

end Cube1873

open Finset APSieve Cube1873

theorem goal_cubic_shortlist_1873 : ∀ (k : ℕ) (A : ℕ → ℕ → ZMod 3),
    39 ≤ k → k ≤ 44 → Columns k 3 A → Shape k χ (weight k A χ) →
    ∀ f : ℕ → ℕ, Named k A f → ∃ c ≤ 2, ∃ z ≤ 1873, Target k c z (weight k A χ) ∧ shortlist k f c z := by
  intro k A hk hu h hw f hf
  exact classify hk hu h hw hf

def Cube1873.Completion : Prop :=
  ∀ (k : ℕ) (A : ℕ → ℕ → ZMod 3) (f : ℕ → ℕ) (c z : ℕ), 39 ≤ k → k ≤ 44 →
    Survives k 3 {163,373,103,193,61,67} A → Named k A f → c ≤ 2 → z ≤ 1873 →
    Target k c z (weight k A χ) → shortlist k f c z → Synchronized k 3 A

theorem goal_edge_e27 : (type_of% @goal_cubic_shortlist_1873) → Completion →
    ∀ k : ℕ, 39 ≤ k → k ≤ 44 → DiagonalTest k 3 {1873,163,373,103,193,61,67} := by
  intro hshort hcomp k hk hu A h
  obtain ⟨f,hf⟩ := named h.1
  have hw := h.2 1873 (by decide) CubeScan.good1873.prime χ CubeScan.good1873.log
  obtain ⟨c,hc,z,hz,ht,hs⟩ := hshort k A hk hu h.1 hw f hf
  exact hcomp k A f c z hk hu ⟨h.1,fun q hq => h.2 q (mem_insert_of_mem hq)⟩ hf hc hz ht hs
