/-
Copyright 2026 Bruce Lee.
Released under the Apache License, Version 2.0.
-/
module

public import Erdos672Cubes.CubeScan
/-! Character tests for cubic columns. -/

@[expose] public section

open Finset APSieve
namespace CubeScan
variable {q g j z i : ℕ}

def χ (q g : ℕ) (x : ZMod q) : ZMod 3 :=
  if x^(q/3) = 1 then 0 else if x^(q/3) = (g : ZMod q) then 1 else 2

structure Good (q g : ℕ) : Prop where
  prime : q.Prime
  big : 44 < q
  exponent : q/3 * 3 = q-1
  small : g < q
  root : (g : ZMod q)^2 + g + 1 = 0
  ne : (g : ZMod q) ≠ 1

lemma Good.log (h : Good q g) : LogLaw (χ q g) := by
  have : Fact q.Prime := ⟨h.prime⟩
  let w : ZMod q := g
  have he : w^2+w+1=0 := h.root
  have hn : w ≠ 1 := h.ne
  have hw : w^3 = 1 := by linear_combination (w-1)*he
  have h2 : w^2 ≠ 1 := fun e => hn (by rwa [pow_succ, e, one_mul] at hw)
  have h3 : w^2 ≠ w := fun e => h2 (by rwa [pow_succ, e, ← pow_two] at hw)
  have vals (x : ZMod q) (hx : x ≠ 0) :
      x^(q/3) = 1 ∨ x^(q/3) = w ∨ x^(q/3) = w^2 := by
    have eq : (x^(q/3))^3 = 1 := by rw [← pow_mul,h.exponent,ZMod.pow_card_sub_one_eq_one hx]
    generalize x^(q/3) = y at *
    have f : (y-1)*(y-w)*(y-w^2) = 0 := by
      linear_combination eq - (y-1)*y*he + (y-1)*hw
    simpa only [mul_eq_zero,sub_eq_zero,or_assoc] using f
  have h4 : w^2*w^2 = w := by linear_combination w*hw
  have ha : w*w^2 = 1 := by linear_combination hw
  have hb : w^2*w = 1 := by linear_combination hw
  intro x y hx hy
  unfold χ
  rw [mul_pow]
  change (if _ then _ else if _ = w then _ else _) =
    (if _ then _ else if _ = w then _ else _) + (if _ then _ else if _ = w then _ else _)
  rcases vals x hx with a|a|a <;> rcases vals y hy with b|b|b <;>
    simp only [a,b,one_mul,mul_one,h4,ha,hb,← pow_two w,hn,h2,h3,ite_true,ite_false] <;> decide

lemma Good.sign (h : Good q g) : χ q g (-1) = 0 := by
  have : Fact q.Prime := ⟨h.prime⟩
  have e := h.log (-1) (-1) (by simp) (by simp)
  rw [neg_one_mul,neg_neg,h.log.one] at e
  exact (show ∀ a : ZMod 3, 0 = a+a → a = 0 by decide) _ e

lemma trit_eq (h : Good q g) (x : ℕ) : trit q g x = (χ q g x).val := by
  have : Fact q.Prime := ⟨h.prime⟩
  have : Fact (1 < q) := ⟨h.prime.one_lt⟩
  have e : ((x : ZMod q)^(q/3)).val = x^(q/3)%q := by rw [← Nat.cast_pow,ZMod.val_natCast]
  have e1 : (x : ZMod q)^(q/3) = 1 ↔ x^(q/3)%q = 1 := by
    rw [← (ZMod.val_injective q).eq_iff,e,ZMod.val_one]
  have eg : (x : ZMod q)^(q/3) = (g : ZMod q) ↔ x^(q/3)%q = g := by
    rw [← (ZMod.val_injective q).eq_iff,e,ZMod.val_natCast,Nat.mod_eq_of_lt h.small]
  unfold trit χ
  simp only [e1,eg]
  split_ifs <;> decide

def word (q g z i : ℕ) : ZMod 3 := if z = q then 0 else χ q g (i-z)

lemma shift_eq (h : Good q g) (hz : z ≤ q) : shift q g z i = (word q g z i).val := by
  have : Fact q.Prime := ⟨h.prime⟩
  unfold word shift
  split
  · rfl
  rw [trit_eq h]
  have hh : (((i+q-z)%q : ℕ) : ZMod q) = (i : ZMod q)-z := by
    rw [← ZMod.val_natCast, ZMod.natCast_zmod_val, Nat.cast_sub (by omega), Nat.cast_add,
        ZMod.natCast_self,add_zero]
  rw [hh]

lemma each_spec {b : ℕ → Bool} {n : ℕ} (h : each b n = true) (hi : i < n) : b i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [each, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · exact h.1
    exact ih h.2 lt

lemma scan_spec {b : ℕ → Bool} {s n r : ℕ} (h : scan b s n (r+1) = true) :
    ∃ t < n, b (s+t) = true ∧ scan b s t r = true := by
  induction n with
  | zero => simp [scan] at h
  | succ n ih =>
    by_cases e : b (s+n) = true
    · exact ⟨n,by omega,e,by simpa [scan,e] using h⟩
    obtain ⟨t,ht,hb,hs⟩ := ih (by simpa [scan,e] using h)
    exact ⟨t,by omega,hb,hs⟩

lemma triple_spec {c : ZMod 3} (h : Good q g) (hj : j ≤ q) (hz : z ≤ q)
    (ht : triple q g j z c.val = true) {B : ℕ → Prop}
    (hb : ∀ a b d, a < b → b < d → d < a+13 → ¬(B a ∧ B b ∧ B d))
    (hw : ∀ i < 26, i ≠ j → i ≠ z → word q g j i ≠ c + word q g z i → B i) :
    j = z ∧ c = 0 := by
  have aux (s : ℕ) (hs : s ≤ 13) (e : scan (bad q g j z c.val) s 13 3 = true) : False := by
    obtain ⟨d,hd,ed,e⟩ := scan_spec e
    obtain ⟨b,hb',eb,e⟩ := scan_spec e
    obtain ⟨a,ha,ea,_⟩ := scan_spec e
    have key (t : ℕ) (ht : t < 13) (et : bad q g j z c.val (s+t) = true) : B (s+t) := by
      simp only [bad,Bool.and_eq_true,bne_iff_ne,shift_eq h hj,shift_eq h hz,← ZMod.val_add] at et
      exact hw _ (by omega) et.1.1 et.1.2 (fun eq => et.2 (congrArg ZMod.val eq))
    exact hb (s+a) (s+b) (s+d) (by omega) (by omega) (by omega)
      ⟨key a (by omega) ea,key b (by omega) eb,key d hd ed⟩
  simp only [triple,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,ZMod.val_eq_zero] at ht
  exact (ht.resolve_right (aux 13 le_rfl)).resolve_right (aux 0 (by decide))

lemma check_spec (h : check q g = true) (hj : j ≤ 44) (hz : z ≤ q) (c : ZMod 3) :
    triple q g (if j = 44 then q else j) z c.val = true :=
  by
    unfold check at h
    have e := each_spec h (Nat.lt_succ_of_le hj)
    have f := each_spec e (Nat.lt_succ_of_le hz)
    exact each_spec f (ZMod.val_lt c)

lemma shape_spec {k : ℕ} {W : ℕ → ZMod 3} (h : Good q g) (hk : k ≤ 44)
    (hs : Shape k (χ q g) W) :
    ∃ z ≤ q, ∃ c, ∀ i < k, i ≠ z → W i = c + word q g z i := by
  have : Fact q.Prime := ⟨h.prime⟩
  rcases hs.2 with ⟨c,hc⟩|⟨c,z,hc⟩
  · exact ⟨q,le_rfl,c,fun i hi _ => by simp [word,hc i hi]⟩
  refine ⟨z.val,(ZMod.val_lt z).le,c,fun i hi he => ?_⟩
  have hn : (i : ZMod q) ≠ z := by
    intro e
    apply he
    rw [← e,ZMod.val_natCast,Nat.mod_eq_of_lt (by have := h.big; omega)]
  rw [hc i hi hn,word,ite_eq_right (ZMod.val_lt z).ne,ZMod.natCast_zmod_val]

set_option maxRecDepth 4096
lemma good61 : Good 61 47 := by constructor <;> decide +kernel
lemma good67 : Good 67 37 := by constructor <;> decide +kernel
lemma good103 : Good 103 46 := by constructor <;> decide +kernel
lemma good193 : Good 193 84 := by constructor <;> decide +kernel
lemma good1873 : Good 1873 114 := by constructor <;> decide +kernel
lemma good163 : Good 163 104 := by constructor <;> decide +kernel
lemma good373 : Good 373 284 := by constructor <;> decide +kernel
end CubeScan
