/-
Copyright 2026 Bruce Lee.
Released under the Apache License, Version 2.0.
-/
module

public import ErdosProofs.Erdos672.AlignCheck

@[expose] public section
/-! A short middle interval suffices to align the two shifts. -/
namespace Joined
open APSieve CubeScan Cube1873
set_option maxHeartbeats 1500000
variable {k c z w : ℕ} {A : ℕ → ℕ → ZMod 3} {f : ℕ → ℕ}

lemma decode (hs : shortlist k f c z) :
    c = cs z ∧ res k 8 (f 2) = xs z ∧ ∃ t < 52, num t = z := by
  unfold shortlist Short at hs
  unfold cs xs num
  rcases hs with h|h|h
  · simp [show z < 44 by omega, show c = 0 by omega, h.2.2.1]
    exact ⟨z,by omega,if_pos (by omega)⟩
  · refine ⟨?_,?_,z-911,by omega,?_⟩ <;> try simp
    all_goals split_ifs <;> omega
  · refine ⟨?_,?_,51,by decide,?_⟩ <;> try simp
    all_goals (try split_ifs) <;> omega

lemma sum_weight (h : Columns k 3 A) (hi : k ≤ 44) {i : ℕ} (hik : i < k) :
    weight k A Cube1873.χ i + weight k A (CubeScan.χ 163 104) i +
    A 2 i + A 11 i + A 29 i + A 37 i - A 43 i = 0 := by
  rw [Cube1873.χ,sparse1873 h hi hik,sparse163 h hi hik]
  have e (x : ZMod 3) : 3*x = 0 := by rw [show (3 : ZMod 3) = 0 by decide, zero_mul]
  linear_combination e (A 2 i) - e (A 43 i)

lemma four {a b u v s t : ℕ} (hab : a < b) (hbu : b < u) (huv : u < v) (hv : v < 20)
    (ha : (7+a)%11 = s ∨ (7+a)%29 = t) (hb : (7+b)%11 = s ∨ (7+b)%29 = t)
    (hu : (7+u)%11 = s ∨ (7+u)%29 = t) (hw : (7+v)%11 = s ∨ (7+v)%29 = t) : False := by
  have q (x : ℕ) (hx : x < 20) : (7+x)%29 = 7+x := Nat.mod_eq_of_lt (by omega)
  rw [q a (by omega)] at ha
  rw [q b (by omega)] at hb
  rw [q u (by omega)] at hu
  rw [q v hv] at hw
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hu with hu|hu <;> rcases hw with hw|hw <;>
    omega

lemma align (lo : 39 ≤ k) (hi : k ≤ 44) (h : Columns k 3 A) (hf : Named k A f)
    (hz : z ≤ 1873) (ht : Target k c z (weight k A Cube1873.χ)) (hs : shortlist k f c z)
    (hw : w ≤ 163) (d : ZMod 3)
    (hd : ∀ i < k, i ≠ w → weight k A (CubeScan.χ 163 104) i = d + word 163 104 w i) :
    w = ws z ∧ d = (cs z : ZMod 3) := by
  obtain ⟨rfl',hx,t,ht',et⟩ := decode hs
  have e := each_spec alignCheck ht'
  unfold checkZ at e
  rw [et] at e
  dsimp only at e
  have g₁ := each_spec e (show w < 164 by omega)
  have g := each_spec g₁ (ZMod.val_lt d)
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at g
  rcases g with ⟨gw,gd⟩|g
  · exact ⟨gw,by rw [← gd,ZMod.natCast_zmod_val]⟩
  have hit (a : ℕ) (ha : a < 20) (hm : mark z w d.val (7+a) = true) :
      (7+a)%11 = res k 11 (f 11) ∨ (7+a)%29 = res k 29 (f 29) := by
    let i := 7+a
    have hik : i < k := by unfold i; omega
    have il : 7 ≤ i := by unfold i; omega
    have iu : i < 37 := by unfold i; omega
    change mark z w d.val i = true at hm
    simp only [mark,Bool.and_eq_true,bne_iff_ne] at hm
    obtain ⟨⟨im,iw⟩,bn⟩ := hm
    have iz : i ≠ z := by intro e; apply im; simp [xs,← e,show i < 44 by omega]
    by_contra! neg
    obtain ⟨x,y⟩ := neg
    have eqn := sum_weight h hi hik
    have hh : weight k A Cube1873.χ i = c + word 1873 114 z i := ht i hik iz
    rw [hh, hd i hik iw, (hf 2 (by decide)).2 i hik, two _ _ _ (by rw [hx]; exact im),hx,
      (hf 11 (by decide)).2 i hik,sparse _ _ _ _ x,(hf 29 (by decide)).2 i hik,sparse _ _ _ _ y,
      middle h hi il iu hik (p:=37) (by decide) le_rfl,
      middle h hi il iu hik (p:=43) (by decide) (by decide),rfl'] at eqn
    apply bn
    rw [← ZMod.val_natCast,shift_eq good1873 hz,shift_eq good163 hw]
    simp only [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.val_eq_zero,forced]
    rw [Nat.cast_add] at eqn
    linear_combination eqn
  obtain ⟨v,hv,ev,g⟩ := scan_spec g
  obtain ⟨u,hu,eu,g⟩ := scan_spec g
  obtain ⟨b,hb,eb,g⟩ := scan_spec g
  obtain ⟨a,ha,ea,_⟩ := scan_spec g
  exact False.elim (four ha hb hu hv (hit a (by omega) ea) (hit b (by omega) eb)
    (hit u (by omega) eu) (hit v hv ev))
end Joined
