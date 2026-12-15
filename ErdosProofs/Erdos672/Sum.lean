/-
Copyright 2026 Bruce Lee.
Released under the Apache License, Version 2.0.
-/
module

public import ErdosProofs.Erdos672.SumCheck
public import ErdosProofs.Erdos672.Finish

@[expose] public section
/-! Soundness of the successive interval filters for the five-column equation. -/
namespace Joined
open Cube1873 CubeScan APSieve
set_option maxHeartbeats 1600000
variable {k c z p a b d u v : ℕ} {A : ℕ → ℕ → ZMod 3} {f : ℕ → ℕ}

def Added (k z : ℕ) (A : ℕ → ℕ → ZMod 3) :=
  ∀ i < k, i ≠ z → (cs z : ZMod 3) + word 1873 114 z i +
    (cs z + word 163 104 (ws z) i) + A 2 i + A 11 i + A 29 i + A 37 i - A 43 i = 0

lemma added (hi : k ≤ 44) (h : Columns k 3 A)
    (ht : Target k c z (weight k A Cube1873.χ)) (hs : shortlist k f c z)
    (hd : ∀ i < k, i ≠ ws z → weight k A (CubeScan.χ 163 104) i = cs z + word 163 104 (ws z) i) :
    Added k z A := by
  intro i hik hn
  have e := sum_weight h hi hik
  have w : i ≠ ws z := by
    unfold shortlist Short at hs
    unfold ws; split_ifs <;> omega
  rw [hd i hik w,ht i hik hn,(decode hs).1] at e
  exact e

def Used (k p : ℕ) (A : ℕ → ℕ → ZMod 3) (q j : ℕ) :=
  (∀ i < k, A q i = col k q j i) ∨ (j = k ∧ p ≤ q)

lemma used_eq {i q j : ℕ} (h : Columns k 3 A) (hf : Named k A f) (hp : q.Prime)
    (hik : i < k) (hl : k-p ≤ i) (hr : i < p) (he : Used k p A q j) :
    col k q j i = A q i := by
  rcases he with he|⟨rfl,hq⟩
  · exact (he i hik).symm
  rw [alone hp h hf hik (by omega) (by omega),col,if_pos rfl]

lemma test_ok (_hi : k ≤ 44) (h : Columns k 3 A) (hf : Named k A f)
    (hz : z ≤ 1873) (hw : ws z ≤ 163) (hx : res k 8 (f 2) = xs z) (he : Added k z A)
    (ha : a = 45 ∨ a = f 2) (hb : b = f 11)
    (hd : Used k p A 29 d) (hu : Used k p A 37 u) (hv : Used k p A 43 v) :
    test k z a b d u v p = true := by
  unfold test
  apply mkEach
  intro t ht
  let i := k-p+t
  have hik : i < k := by unfold i; omega
  have hl : k-p ≤ i := by unfold i; omega
  have hr : i < p := by unfold i; omega
  change testRow k z a b d u v i = true
  simp only [testRow,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  by_cases hn : i = z ∨ a = 45 ∧ i%8 = xs z
  · exact Or.inl hn
  right
  have a2 : ((if a = 45 then forced z i else C k 2 a i : ℕ) : ZMod 3) = A 2 i := by
    rw [(hf 2 (by decide)).2 i hik]
    split
    · rw [two k i (f 2) (by rw [hx]; tauto),hx]; rfl
    rw [C_eq, show a = f 2 by tauto]
  rw [← Nat.dvd_iff_mod_eq_zero,← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,a2,C_eq,shift_eq good1873 hz,
    shift_eq good163 hw,ZMod.natCast_zmod_val,hb,← (hf 11 (by decide)).2 i hik,
    used_eq h hf (by decide) hik hl hr hd,used_eq h hf (by decide) hik hl hr hu,
    used_eq h hf (by decide) hik hl hr hv,show (2 : ZMod 3) = -1 by decide]
  linear_combination he i hik (fun e => hn (Or.inl e))

lemma classifyFive (lo : 39 ≤ k) (hi : k ≤ 44) (h : Columns k 3 A) (hf : Named k A f)
    (hz : z ≤ 1873) (hw : ws z ≤ 163) (hs : shortlist k f c z) (he : Added k z A) :
    ∃ a b d u v, allowed k z a b d u v = true ∧ AtOff k z A 2 a ∧ AtOff k z A 11 b ∧
      AtOff k z A 29 d ∧ AtOff k z A 37 u ∧ AtOff k z A 43 v := by
  obtain ⟨_,hx,n,hn,en⟩ := decode hs
  obtain ⟨d,hd,dd,ed⟩ := highName (p:=29) (by decide) h hf
  obtain ⟨u,hu,uu,eu⟩ := highName (p:=37) (by decide) h hf
  obtain ⟨v,hv,vv,ev⟩ := highName (p:=43) (by decide) h hf
  obtain ⟨ha,ea⟩ := hf 2 (by decide)
  obtain ⟨hb,eb⟩ := hf 11 (by decide)
  refine ⟨f 2,f 11,d,u,v,?_,fun i hi _ => ea i hi,fun i hi _ => eb i hi,
    fun i hi _ => ed i hi,fun i hi _ => eu i hi,fun i hi _ => ev i hi⟩
  have s := checked lo hi
  unfold sumCheck at s
  have t := each_spec s hn
  dsimp only at t
  rw [en] at t
  have e₁ := each_spec t (Nat.lt_succ_of_le hb)
  have s₁ : test k z 45 (f 11) k k k 29 = true := test_ok hi h hf hz hw hx he (.inl rfl) rfl
    (.inr ⟨rfl,le_rfl⟩) (.inr ⟨rfl,by decide⟩) (.inr ⟨rfl,by decide⟩)
  simp only [s₁,Bool.not_true,Bool.false_or] at e₁
  have e₂ := each_spec e₁ (Nat.lt_succ_of_le hd)
  have s₂ : test k z 45 (f 11) d k k 37 = true := test_ok hi h hf hz hw hx he (.inl rfl) rfl
    (.inl ed) (.inr ⟨rfl,le_rfl⟩) (.inr ⟨rfl,by decide⟩)
  simp only [dd,s₂,Bool.not_true,Bool.false_or] at e₂
  have e₃ := each_spec e₂ (Nat.lt_succ_of_le ha)
  have s₃ : test k z (f 2) (f 11) d k k 37 = true := test_ok hi h hf hz hw hx he (.inr rfl) rfl
    (.inl ed) (.inr ⟨rfl,le_rfl⟩) (.inr ⟨rfl,by decide⟩)
  simp only [hx,bne_self_eq_false,s₃,Bool.not_true,Bool.false_or] at e₃
  have e₄ := each_spec e₃ (Nat.lt_succ_of_le hu)
  have s₄ : test k z (f 2) (f 11) d u k 43 = true := test_ok hi h hf hz hw hx he (.inr rfl) rfl
    (.inl ed) (.inl eu) (.inr ⟨rfl,le_rfl⟩)
  simp only [uu,s₄,Bool.not_true,Bool.false_or] at e₄
  have e₅ := each_spec e₄ (Nat.lt_succ_of_le hv)
  have s₅ : test k z (f 2) (f 11) d u v 44 = true := test_ok hi h hf hz hw hx he (.inr rfl) rfl
    (.inl ed) (.inl eu) (.inl ev)
  simpa only [vv,s₅,Bool.not_true,Bool.false_or] using e₅

lemma AtOff.transfer {j : ℕ} (h : AtOff k z A p a) (e : same k z p a j = true) :
    AtOff k z A p j := by
  intro i hik hn
  unfold same at e
  have eq := each_spec e hik
  rw [Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at eq
  rw [h i hik hn,← C_eq,eq.resolve_left hn,C_eq]

lemma leaves (lo : 39 ≤ k) (hi : k ≤ 44) (h : Columns k 3 A) (hf : Named k A f)
    (ht : Target k c z (weight k A Cube1873.χ)) (hs : shortlist k f c z)
    (ha : AtOff k z A 2 a) (hb : AtOff k z A 11 b) (hd : AtOff k z A 29 d)
    (hu : AtOff k z A 37 u) (hv : AtOff k z A 43 v) (e : allowed k z a b d u v = true) :
    Almost k A := by
  simp only [allowed,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at e
  obtain ⟨hz,e⟩ := e
  have aux (w s x y t l : ℕ) (chk : lastCheck 44 w s t l false = true)
      (g : special k z a b d u v w s x y t l = true) : Almost k A := by
    simp only [special,Bool.and_eq_true,beq_iff_eq] at g
    obtain ⟨⟨⟨⟨⟨⟨ek,ez⟩,ga⟩,_⟩,_⟩,gu⟩,gv⟩ := g
    rw [← ek,← ez] at chk
    exact finish hi h hf hz ht hs (ha.transfer ga) (hu.transfer gu) (hv.transfer gv)
      (fun bad => by contradiction) chk
  rcases e with (((e|e)|e)|e)|e
  · simp only [standard,Bool.and_eq_true] at e
    obtain ⟨⟨⟨⟨ga,gb⟩,gd⟩,gu⟩,gv⟩ := e
    refine finish hi h hf hz ht hs (ha.transfer ga) (hu.transfer gu) (hv.transfer gv)
      (fun _ => ?_) (usual lo hi hz)
    exact ⟨isMatch hi hz (ha.transfer ga),isMatch hi hz (hb.transfer gb),
      isMatch hi hz (hd.transfer gd),isMatch hi hz (hu.transfer gu),isMatch hi hz (hv.transfer gv)⟩
  · exact aux _ _ _ _ _ _ extra1 e
  · exact aux _ _ _ _ _ _ extra2 e
  · exact aux _ _ _ _ _ _ extra3 e
  · exact aux _ _ _ _ _ _ extra4 e

end Joined

/-- On 39 through 44 rows the two cubic characters alone force near synchronization. -/
theorem goal_cubic_two_projection_join : CubeScan.Join := by
  intro k A lo hi h p q
  obtain ⟨f,hf⟩ := Cube1873.named h
  obtain ⟨c,_,z,hz,ht,hs⟩ := Cube1873.classify lo hi h p hf
  obtain ⟨w,hw,r,hr⟩ := CubeScan.shape_spec CubeScan.good163 hi q
  obtain ⟨ew,er⟩ := Joined.align lo hi h hf hz ht hs hw r hr
  subst w r
  have he := Joined.added hi h ht hs hr
  obtain ⟨a,b,d,u,v,e,ha,hb,hd,hu,hv⟩ := Joined.classifyFive lo hi h hf hz hw hs he
  exact Joined.leaves lo hi h hf ht hs ha hb hd hu hv e

open APSieve CubeScan Finset

theorem goal_cubic_three_projection_core : CubeScan.Core :=
  core_of_join goal_cubic_two_projection_join

theorem goal_cubic_diagonal_seven : ∀ k : ℕ, 39 ≤ k → k ≤ 44 →
    DiagonalTest k 3 {1873,163,373,103,193,61,67} :=
  diagonal goal_cubic_three_projection_core

theorem goal_cubic_shortlist_complete : Cube1873.Completion := by
  intro k A f c z lo hi surv hf hc hz ht hs
  have h := surv.1
  have proj (q g : ℕ) (hg : Good q g) (mem : q ∈ ({163,373,103,193,61,67} : Finset ℕ)) :
      Project q g k A := surv.2 q mem hg.prime _ hg.log
  obtain ⟨w,hw,r,hr⟩ := shape_spec good163 hi (proj _ _ good163 (by decide))
  obtain ⟨ew,er⟩ := Joined.align lo hi h hf hz ht hs hw r hr
  subst w r
  have he := Joined.added hi h ht hs hr
  obtain ⟨a,b,d,u,v,e,ha,hb,hd,hu,hv⟩ := Joined.classifyFive lo hi h hf hz hw hs he
  have almost := Joined.leaves lo hi h hf ht hs ha hb hd hu hv e
  exact complete lo hi h (five lo hi h almost (proj _ _ good373 (by decide)))
    (proj _ _ good103 (by decide)) (proj _ _ good193 (by decide))
    (proj _ _ good61 (by decide)) (proj _ _ good67 (by decide))

/-- Only the classical three-cube obstruction remains for the six lengths. -/
theorem cubes39_44_of_rigidity (hr : Rigid 3) :
    ∀ k n d q : ℕ, 39 ≤ k → k ≤ 44 → 0 < n → 0 < d → Nat.Coprime n d →
      (∏ i ∈ range k, (n + i*d)) ≠ q ^ 3 :=
  reduction_join ⟨hr,goal_cubic_two_projection_join⟩
