/-
Copyright 2026 Bruce Lee.
Released under the Apache License, Version 2.0.
-/
module

public import ErdosProofs.Erdos672.FiveScan

@[expose] public section
/-! The third whole-word projection removes exceptions and synchronizes 5. -/
namespace CubeScan
open APSieve Finset
variable {k p i j z q g : ℕ} {A : ℕ → ℕ → ZMod 3}

lemma five_sep (hj : j ≤ 44) (hz : z ≤ 373) (c : ZMod 3) (t : ℕ)
    (hw : ∀ i : ℕ, 2 ≤ i → i < 22 → i ≠ j → i ≠ z →
      word 373 284 (if j = 44 then 373 else j) i ≠ c + word 373 284 z i →
        i%5 = j%5 ∨ i%5 = t%5) :
    (if j = 44 then 373 else j) = z ∧ c = 0 := by
  have h := check373
  unfold check5 at h
  have e := each_spec h (Nat.lt_succ_of_le hj)
  have f := each_spec e (Nat.lt_succ_of_le hz)
  have ht := each_spec f (ZMod.val_lt c)
  simp only [triple5,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,ZMod.val_eq_zero] at ht
  refine ht.resolve_right ?_
  let r := if j = 44 then 373 else j
  let B := bad 373 284 r z c.val
  have one (i : ℕ) (lo : 2 ≤ i) (hi : i < 22) (b : B i = true) : i%5 = j%5 ∨ i%5 = t%5 := by
    have hr : r ≤ 373 := by unfold r; split <;> omega
    simp only [B,bad,Bool.and_eq_true,bne_iff_ne,shift_eq good373 hr,shift_eq good373 hz,← ZMod.val_add] at b
    apply hw i lo hi _ b.1.2 (fun eq => b.2 (congrArg ZMod.val eq))
    have := b.1.1
    unfold r at this
    split at this <;> omega
  have key (a : ℕ) (ha : a < 5) (ba : lift5 B (2+a) = true) : (2+a)%5 = j%5 ∨ (2+a)%5 = t%5 := by
    simp only [lift5,Bool.or_eq_true] at ba
    rcases ba with ((b|b)|b)|b
    · exact one _ (by omega) (by omega) b
    · have := one (2+a+5) (by omega) (by omega) b; omega
    · have := one (2+a+10) (by omega) (by omega) b; omega
    · have := one (2+a+15) (by omega) (by omega) b; omega
  intro hs
  obtain ⟨d,hd,ed,hs⟩ := scan_spec hs
  obtain ⟨b,hb,eb,hs⟩ := scan_spec hs
  obtain ⟨a,ha,ea,_⟩ := scan_spec hs
  have qa := key a (by omega) ea
  have qb := key b (by omega) eb
  have qd := key d hd ed
  omega

lemma local_match (h : Good q g) (hk : k ≤ 44) (hp : p.Prime) (hpk : p < k)
    (hne : χ q g p ≠ 0) (hj : j < k ∨ j = 44)
    (hm : ∀ t : ℕ, t.Prime → t < k → t ≠ p → χ q g t ≠ 0 → A t i = entry j t i)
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
    rw [hm t htp' (mem_range.mp htk) htp e,sub_self]

lemma five_hit {t : ℕ} (ht : t < 44) :
    ∃ i : ℕ, 2 ≤ i ∧ i < 22 ∧ i ≠ t ∧ i%5 = t%5 ∧ (Nat.dist i t).factorization 5 = 1 := by
  have aux : ∀ t : Fin 44, ∃ i : Fin 22, 2 ≤ i.val ∧ i.val ≠ t.val ∧ i.val%5 = t.val%5 ∧
      (Nat.dist i.val t.val).factorization 5 = 1 := by decide +kernel
  obtain ⟨i,hi,h⟩ := aux ⟨t,ht⟩
  exact ⟨i,hi,i.isLt,h⟩

/-- After the second projection allow a discrepancy in the 3-column at
1 or 42 only, and in columns 7,41 only if the 3-column also differs. -/
def Almost (k : ℕ) (A : ℕ → ℕ → ZMod 3) : Prop :=
  ∃ j, (j < k ∨ j = 44) ∧
    (∀ i < k, i ≠ j → A 3 i ≠ entry j 3 i → (i = 1 ∨ i = 42) ∧ i%5 ≠ j%5) ∧
    (MatchAt k A j 3 → MatchAt k A j 7 ∧ MatchAt k A j 41) ∧
    ∀ p : ℕ, p.Prime → p < k → p ≠ 17 → p ≠ 31 → p ≠ 13 → p ≠ 23 →
      p ≠ 3 → p ≠ 7 → p ≠ 41 → p ≠ 5 → MatchAt k A j p

def Join : Prop := ∀ (k : ℕ) (A : ℕ → ℕ → ZMod 3), 39 ≤ k → k ≤ 44 → Columns k 3 A →
  Project 1873 114 k A → Project 163 104 k A → Almost k A

set_option maxRecDepth 4096 in
theorem five (lo : 39 ≤ k) (hi : k ≤ 44) (hc : Columns k 3 A) (ha : Almost k A)
    (hs : Project 373 284 k A) : Partial k A := by
  obtain ⟨j,hj,he,hrel,hm⟩ := ha
  obtain ⟨z,hz,c,hw⟩ := shape_spec good373 hi hs
  let r := if j = 44 then 373 else j
  let W := weight k A (χ 373 284)
  have other (p : ℕ) (hp : p.Prime) (hpk : p < k) (hn : χ 373 284 p ≠ 0) (a : p ≠ 3) (b : p ≠ 5) :
      MatchAt k A j p := by
    refine hm p hp hpk ?_ ?_ ?_ ?_ a ?_ ?_ b <;> rintro rfl <;> exact hn (by decide +kernel)
  have off (i : ℕ) (hik : i < k) (hij : i ≠ j) (h3 : A 3 i = entry j 3 i) :
      W i = word 373 284 r i ↔ A 5 i = entry j 5 i := by
    apply local_match good373 hi (by decide) (by omega) (by decide +kernel) hj _ hik hij
    intro p hp hpk b hn
    by_cases a : p = 3
    · subst p; exact h3
    exact other p hp hpk hn a b i hik hij
  obtain ⟨t,ht⟩ := supported hc (show Nat.Prime 5 by decide)
  have eq : r = z ∧ c = 0 := by
    apply five_sep (by omega) hz c t
    intro i il ih hij hiz bad
    have hik : i < k := by omega
    have h3 : A 3 i = entry j 3 i := by by_contra h; have := he i hik hij h; omega
    by_cases e : i%5 = j%5
    · exact Or.inl e
    right
    by_contra f
    apply bad
    rw [← hw i hik hiz]
    exact ((off i hik hij h3).mpr (by simp [ht i hik f,entry,dist_zero (p := 5) e])).symm
  have ww (i : ℕ) (hik : i < k) (hij : i ≠ j) : W i = word 373 284 r i := by
    have hiz : i ≠ z := by rw [← eq.1]; unfold r; split <;> omega
    exact (hw i hik hiz).trans (by rw [eq.2,zero_add,eq.1])
  have away (i : ℕ) (hik : i < k) (hn : i%5 ≠ j%5) : A 5 i = entry j 5 i := by
    have zero (u : ℕ) (hu : u%5 ≠ j%5) : entry j 5 u = 0 := by
      simp [entry,dist_zero (p := 5) hu]
    rw [zero i hn]
    rcases (hc 5 (by decide)).2 with h0|⟨x,hx,hx'⟩
    · exact h0 i hik
    by_cases e : x%5 = j%5
    · rw [hx' i hik (by omega), dist_zero (p := 5) (a := i) (b := x) (by change i%5 ≠ x%5; omega),Nat.cast_zero]
    obtain ⟨u,ul,uh,ux,um,uv⟩ := five_hit (show x < 44 by omega)
    have uk : u < k := by omega
    have uj : u ≠ j := by omega
    have h3 : A 3 u = entry j 3 u := by by_contra h; have := he u uk uj h; omega
    have hu := (off u uk uj h3).mp (ww u uk uj)
    rw [hx' u uk ux,uv,Nat.cast_one,zero u (by omega)] at hu
    exact (one_ne_zero hu).elim
  have m3 : MatchAt k A j 3 := by
    intro i hik hij
    by_contra bad
    have err := (he i hik hij bad).2
    apply bad
    refine (local_match good373 hi (p := 3) (by decide) (by omega) (by decide +kernel) hj ?_ hik hij).mp (ww i hik hij)
    intro p hp hpk a hn
    by_cases b : p = 5
    · subst p; exact away i hik err
    exact other p hp hpk hn a b i hik hij
  refine ⟨j,hj,fun p hp hpk a b d e => ?_⟩
  by_cases f : p = 3
  · subst p; exact m3
  by_cases g : p = 7
  · subst p; exact (hrel m3).1
  by_cases h : p = 41
  · subst p; exact (hrel m3).2
  by_cases l : p = 5
  · subst p; exact fun i hik hij => (off i hik hij (m3 i hik hij)).mp (ww i hik hij)
  exact hm p hp hpk a b d e f g h l

lemma core_of_join (h : Join) : Core :=
  fun k A lo hi hc s t u => five lo hi hc (h k A lo hi hc s t) u

theorem reduction_join (h : Rigid 3 ∧ Join) : ∀ k n d q : ℕ, 39 ≤ k → k ≤ 44 → 0 < n → 0 < d →
    Nat.Coprime n d → (∏ i ∈ range k, (n + i*d)) ≠ q ^ 3 := reduction ⟨h.1,core_of_join h.2⟩
end CubeScan
