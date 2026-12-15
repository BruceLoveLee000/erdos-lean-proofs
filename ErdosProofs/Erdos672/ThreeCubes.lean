/-
Copyright 2026 Bruce Lee.
Released under the Apache License, Version 2.0.
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Three
public import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
public import Mathlib.RingTheory.Int.Basic

@[expose] public section

/-!
# Three cubes in arithmetic progression

Three positive cubes are never in non-trivial arithmetic progression: if `a³ + c³ = 2b³` with
`a, b, c > 0`, then `a = b = c` (Euler). This file proves it as `threeCubesInAP`.

The proof is Euler's descent.

1. **Cube lemma** (`cube_form_int`). If `u² + 3v² = q³` with `gcd(u, 3v) = 1` and `u + v` odd,
   then `u = s³ − 9st²` and `v = 3s²t − 3t³` for some integers `s, t`. This is proved in the ring
   of integers of `ℚ(ζ₃)`, which Mathlib shows is a principal ideal domain
   (`IsCyclotomicExtension.Rat.three_pid`) with units `±1, ±ζ, ±ζ²`
   (`IsCyclotomicExtension.Rat.Three.Units.mem`). The factors `u ± v√−3` are coprime, so
   `u + v√−3` is a unit times a cube; a parity argument rules out the units `±ζ, ±ζ²`.
2. **Descent** (`descent`). Let `x³ + y³ = 2z³` with `x, y` coprime and `x ≠ ±y`. Write
   `x = u + v`, `y = u − v`, so `u(u² + 3v²) = z³`. If `3 ∤ u`, the cube lemma applied to
   `u² + 3v²` gives `u = s(s − 3t)(s + 3t)`, three coprime factors, hence three cubes
   `α³, β³, γ³` with `β³ + γ³ = 2α³`. If `u = 3w`, the cube lemma applied to `v² + 3w²` gives
   `w = 3t(s − t)(s + t)` and cubes with `γ³ + (−β)³ = 2α³`. In both cases `|α| < |z|`.
3. **Reduction** (`eq_of_cube_add_cube`). A solution in positive integers is reduced to a
   coprime one by dividing by `gcd(a, c)`.
-/

open NumberField

namespace Erdos672Proof

/-- No three positive cubes are in non-trivial arithmetic progression: for `x, y > 0`, the numbers
`x`, `x + y`, `x + 2y` are not all cubes. Proved below as `threeCubesInAP`. -/
def ThreeCubesInAP : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y → ¬ ∀ s < 3, ∃ t : ℕ, x + s * y = t ^ 3

namespace ThreeCubes

section Eisenstein

/-! ### Arithmetic in `ℤ[ζ₃]` -/

variable {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ 3)

/-- `ζ² + ζ + 1 = 0`. -/
theorem omega_sq : hζ.toInteger ^ 2 + hζ.toInteger + 1 = 0 := by
  have := IsCyclotomicExtension.Rat.Three.eta_sq_add_eta_add_one hζ
  simpa using this

variable [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- Every element of `𝓞 K` is `a + bζ` with `a, b ∈ ℤ`. -/
theorem coords (x : 𝓞 K) : ∃ a b : ℤ, x = a + b * hζ.toInteger := by
  have hx : x ∈ Algebra.adjoin ℤ {hζ.toInteger} := by
    rw [← hζ.integralPowerBasis_gen, hζ.integralPowerBasis.adjoin_gen_eq_top]
    trivial
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rw [Set.mem_singleton_iff] at hy
    exact ⟨0, 1, by simp [hy]⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, b, rfl⟩ := hy
    obtain ⟨c, d, rfl⟩ := hz
    exact ⟨a + c, b + d, by push_cast; ring⟩
  | mul y z _ _ hy hz =>
    obtain ⟨a, b, rfl⟩ := hy
    obtain ⟨c, d, rfl⟩ := hz
    refine ⟨a * c - b * d, a * d + b * c - b * d, ?_⟩
    push_cast
    linear_combination (b * d : 𝓞 K) * omega_sq hζ

omit [IsCyclotomicExtension {3} ℚ K] in
/-- The coordinates in `a + bζ` are unique. -/
theorem coords_eq_zero {a b : ℤ} (h : (a : 𝓞 K) + b * hζ.toInteger = 0) : a = 0 ∧ b = 0 := by
  have h2 : ((a ^ 2 - a * b + b ^ 2 : ℤ) : 𝓞 K) = 0 := by
    push_cast
    linear_combination (a + b * hζ.toInteger ^ 2) * h +
      (b ^ 2 - a * b - b ^ 2 * hζ.toInteger) * omega_sq hζ
  have h3 : a ^ 2 - a * b + b ^ 2 = 0 := by exact_mod_cast h2
  constructor <;> nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]


/-- Multiplying by a power of `ζ`, any cube in `𝓞 K` is the cube of some `s + t√−3`, where
`√−3 = 2ζ + 1`. -/
theorem cube_normal (γ : 𝓞 K) :
    ∃ s t : ℤ, γ ^ 3 = ((s : 𝓞 K) + t * (2 * hζ.toInteger + 1)) ^ 3 := by
  have hω := omega_sq hζ
  have hω3 : hζ.toInteger ^ 3 = 1 := hζ.toInteger_cube_eq_one
  obtain ⟨c, d, rfl⟩ := coords hζ γ
  rcases Int.even_or_odd d with ⟨t, ht⟩ | hd
  · refine ⟨c - t, t, ?_⟩
    congr 1
    push_cast [ht]; ring
  rcases Int.even_or_odd c with ⟨t, ht⟩ | hc
  · refine ⟨d - c + t, -t, ?_⟩
    have : ((d - c + t : ℤ) : 𝓞 K) + ((-t : ℤ) : 𝓞 K) * (2 * hζ.toInteger + 1) =
        hζ.toInteger ^ 2 * (c + d * hζ.toInteger) := by
      push_cast [ht]; linear_combination (-(t : 𝓞 K) - t - d * hζ.toInteger + d) * hω
    rw [this, mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hω3, one_pow, one_mul]
  · obtain ⟨t, ht⟩ : Even (c - d) := by
      rcases hc with ⟨x, rfl⟩; rcases hd with ⟨y, rfl⟩; exact ⟨x - y, by ring⟩
    refine ⟨-d - t, t, ?_⟩
    have : ((-d - t : ℤ) : 𝓞 K) + ((t : ℤ) : 𝓞 K) * (2 * hζ.toInteger + 1) =
        hζ.toInteger * (c + d * hζ.toInteger) := by
      have hc' : (c : 𝓞 K) = d + t + t := by exact_mod_cast (by omega : c = d + t + t)
      push_cast; rw [hc']; linear_combination (-(d : 𝓞 K)) * hω
    rw [this, mul_pow, hω3, one_mul]


attribute [local instance] IsCyclotomicExtension.Rat.three_pid

include hζ in
/-- **Cube lemma.** If `u² + 3v² = q³` with `gcd(u, 3v) = 1` and `u + v` odd, then
`u + v√−3 = (s + t√−3)³`. -/
theorem cube_form {u v q : ℤ} (huv : IsCoprime u (3 * v)) (hodd : Odd (u + v))
    (h : u ^ 2 + 3 * v ^ 2 = q ^ 3) :
    ∃ s t : ℤ, u = s ^ 3 - 9 * s * t ^ 2 ∧ v = 3 * s ^ 2 * t - 3 * t ^ 3 := by
  set ω := hζ.toInteger with hωdef
  have hω : ω ^ 2 + ω + 1 = 0 := omega_sq hζ
  set r : 𝓞 K := 2 * ω + 1 with hrdef
  have hr : r ^ 2 = -3 := by linear_combination 4 * hω
  obtain ⟨a, b, hab⟩ := huv
  have hab' : (a : 𝓞 K) * u + b * (3 * v) = 1 := by
    exact_mod_cast congrArg (Int.cast (R := 𝓞 K)) hab
  obtain ⟨k, hk⟩ : ∃ k, u ^ 2 + 3 * v ^ 2 = 2 * k + 1 := by
    obtain ⟨m, hm⟩ := hodd
    exact ⟨2 * m ^ 2 + 2 * m - 2 * m * v - v + 2 * v ^ 2, by
      have : u = 2 * m + 1 - v := by omega
      subst this; ring⟩
  have hk' : (u : 𝓞 K) ^ 2 + 3 * v ^ 2 = 2 * k + 1 := by
    exact_mod_cast congrArg (Int.cast (R := 𝓞 K)) hk
  have hq' : (u : 𝓞 K) ^ 2 + 3 * v ^ 2 = (q : 𝓞 K) ^ 3 := by
    exact_mod_cast congrArg (Int.cast (R := 𝓞 K)) h
  have hcop : IsCoprime ((u : 𝓞 K) + v * r) (u - v * r) :=
    ⟨(u - v * r) - k * (a - b * r), -k * (a + b * r), by
      linear_combination (2 * k * b * v - v ^ 2 : 𝓞 K) * hr - 2 * (k : 𝓞 K) * hab' + hk'⟩
  have hprod : ((u : 𝓞 K) + v * r) * (u - v * r) = (q : 𝓞 K) ^ 3 := by
    linear_combination hq' - (v : 𝓞 K) ^ 2 * hr
  obtain ⟨γ, ε, hε⟩ := exists_associated_pow_of_mul_eq_pow' hcop hprod
  obtain ⟨s, t, hst⟩ := cube_normal hζ γ
  have hexp : ((s : 𝓞 K) + t * r) ^ 3 =
      ((s ^ 3 - 9 * s * t ^ 2 + (3 * s ^ 2 * t - 3 * t ^ 3) : ℤ) : 𝓞 K) +
        ((2 * (3 * s ^ 2 * t - 3 * t ^ 3) : ℤ) : 𝓞 K) * ω := by
    push_cast; linear_combination (3 * s * t ^ 2 + t ^ 3 * r : 𝓞 K) * hr
  rw [hst, hexp] at hε
  generalize hX : s ^ 3 - 9 * s * t ^ 2 = X at hε
  generalize hY : 3 * s ^ 2 * t - 3 * t ^ 3 = Y at hε
  have hα : (u : 𝓞 K) + v * r = ((u + v : ℤ) : 𝓞 K) + ((2 * v : ℤ) : 𝓞 K) * ω := by
    push_cast; ring
  rw [hα] at hε
  have hm := IsCyclotomicExtension.Rat.Three.Units.mem hζ ε
  obtain ⟨m, hm'⟩ := hodd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Units.val_one, mul_one] at hε
    have := coords_eq_zero hζ (a := X + Y - (u + v)) (b := 2 * Y - 2 * v) (by
      push_cast at hε ⊢; linear_combination hε)
    exact ⟨s, t, by omega, by omega⟩
  · simp only [Units.val_neg, Units.val_one, mul_neg, mul_one] at hε
    have := coords_eq_zero hζ (a := X + Y + (u + v)) (b := 2 * Y + 2 * v) (by
      push_cast at hε ⊢; linear_combination -hε)
    exact ⟨-s, -t, by rw [show u = -X by omega, ← hX]; ring,
      by rw [show v = -Y by omega, ← hY]; ring⟩
  · simp only [IsUnit.unit_spec, ← hωdef] at hε
    have := coords_eq_zero hζ (a := -2 * Y - (u + v)) (b := X + Y - 2 * Y - 2 * v) (by
      push_cast at hε ⊢; linear_combination hε - (2 * Y : 𝓞 K) * hω)
    omega
  · simp only [Units.val_neg, IsUnit.unit_spec, ← hωdef] at hε
    have := coords_eq_zero hζ (a := 2 * Y - (u + v)) (b := -(X + Y - 2 * Y) - 2 * v) (by
      push_cast at hε ⊢; linear_combination hε + (2 * Y : 𝓞 K) * hω)
    omega
  · simp only [Units.val_pow_eq_pow_val, IsUnit.unit_spec, ← hωdef] at hε
    have := coords_eq_zero hζ (a := (2 * Y - (X + Y)) - (u + v)) (b := -(X + Y) - 2 * v) (by
      push_cast at hε ⊢; linear_combination hε - (X + Y + 2 * Y * (ω - 1) : 𝓞 K) * hω)
    omega
  · simp only [Units.val_neg, Units.val_pow_eq_pow_val, IsUnit.unit_spec, ← hωdef] at hε
    have := coords_eq_zero hζ (a := -(2 * Y - (X + Y)) - (u + v)) (b := (X + Y) - 2 * v) (by
      push_cast at hε ⊢; linear_combination hε + (X + Y + 2 * Y * (ω - 1) : 𝓞 K) * hω)
    omega


end Eisenstein

/-! ### The descent over `ℤ` -/

/-- The cube lemma, with `K = ℚ(ζ₃)`. -/
theorem cube_form_int {u v q : ℤ} (huv : IsCoprime u (3 * v)) (hodd : Odd (u + v))
    (h : u ^ 2 + 3 * v ^ 2 = q ^ 3) :
    ∃ s t : ℤ, u = s ^ 3 - 9 * s * t ^ 2 ∧ v = 3 * s ^ 2 * t - 3 * t ^ 3 :=
  haveI : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  cube_form (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)) huv hodd h


/-- Coprime integers are not both even. -/
theorem two_not_dvd_of_coprime {a b : ℤ} (h : IsCoprime a b) (ha : 2 ∣ a) (hb : 2 ∣ b) :
    False := by
  have := h.isUnit_of_dvd' ha hb
  rw [Int.isUnit_iff] at this
  omega

/-- Coprime integers are not both divisible by `3`. -/
theorem three_not_dvd_of_coprime {a b : ℤ} (h : IsCoprime a b) (ha : 3 ∣ a) (hb : 3 ∣ b) :
    False := by
  have := h.isUnit_of_dvd' ha hb
  rw [Int.isUnit_iff] at this
  omega

/-- The size estimate for the descent: if `α³ ∣ u ≠ 0` and `u W = z³` with `|W| > 1`, then
`|α| < |z|`. -/
theorem natAbs_lt {α u W z : ℤ} (hu : u ≠ 0) (hd : α ^ 3 ∣ u) (hW : 1 < W.natAbs)
    (hz : u * W = z ^ 3) : α.natAbs < z.natAbs := by
  have h1 : (α ^ 3).natAbs ≤ u.natAbs := Int.natAbs_le_of_dvd_ne_zero hd hu
  have h2 : u.natAbs < (z ^ 3).natAbs := by
    rw [← hz, Int.natAbs_mul]
    have : 0 < u.natAbs := Int.natAbs_pos.2 hu
    nlinarith
  rw [Int.natAbs_pow] at h1 h2
  exact lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) (by omega)

/-- Three pairwise coprime integers whose product is a cube are cubes. -/
theorem cube_parts {a b c p : ℤ} (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (h : a * (b * c) = p ^ 3) : (∃ x, a = x ^ 3) ∧ (∃ y, b = y ^ 3) ∧ ∃ z, c = z ^ 3 := by
  obtain ⟨⟨x, hx⟩, ⟨r, hr⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd (hab.mul_right hac) (by decide) h
  obtain ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd hbc (by decide) hr
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩

/-- **Descent.** If `x³ + y³ = 2z³` with `x, y` coprime, then `x = y` or `x = −y`. By strong
induction on `|z|`. -/
theorem descent (n : ℕ) : ∀ x y z : ℤ, z.natAbs = n → IsCoprime x y →
    x ^ 3 + y ^ 3 = 2 * z ^ 3 → x = y ∨ x + y = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x y z hn hxy he
  by_contra hne
  push Not at hne
  obtain ⟨hne1, hne2⟩ := hne
  have hpar : Even (x + y) := by
    have : Even (x ^ 3 + y ^ 3) := ⟨z ^ 3, by linear_combination he⟩
    rw [Int.even_add, Int.even_pow, Int.even_pow] at this
    rw [Int.even_add]
    simpa using this
  obtain ⟨u, v, rfl, rfl⟩ : ∃ u v, x = u + v ∧ y = u - v := by
    obtain ⟨u, hu⟩ := hpar
    exact ⟨u, x - u, by ring, by omega⟩
  have hu0 : u ≠ 0 := by intro h; apply hne2; rw [h]; ring
  have hv0 : v ≠ 0 := by intro h; apply hne1; rw [h]; ring
  have hz : u * (u ^ 2 + 3 * v ^ 2) = z ^ 3 := by
    have : 2 * (u * (u ^ 2 + 3 * v ^ 2)) = 2 * z ^ 3 := by linear_combination he
    linarith
  have hcuv : IsCoprime u v := by
    obtain ⟨a, b, h⟩ := hxy
    exact ⟨a + b, a - b, by linear_combination h⟩
  have hodd : Odd (u + v) := by
    rcases Int.even_or_odd (u + v) with ⟨p, hp⟩ | h
    · exact (two_not_dvd_of_coprime hxy ⟨p, by omega⟩ ⟨p - v, by omega⟩).elim
    · exact h
  have hW : 1 < (u ^ 2 + 3 * v ^ 2).natAbs := by
    have : 0 < v ^ 2 := by positivity
    have : 0 ≤ u ^ 2 := by positivity
    omega
  by_cases h3 : (3 : ℤ) ∣ u
  · -- `u = 3 w`
    obtain ⟨w, rfl⟩ := h3
    have hw0 : w ≠ 0 := by rintro rfl; simp at hu0
    have h3v : ¬ (3 : ℤ) ∣ v := fun h ↦ three_not_dvd_of_coprime hcuv ⟨w, rfl⟩ h
    have hcvw : IsCoprime v w := by
      obtain ⟨a, b, h⟩ := hcuv
      exact ⟨b, 3 * a, by linear_combination h⟩
    have hz' : (9 * w) * (v ^ 2 + 3 * w ^ 2) = z ^ 3 := by linear_combination hz
    have hc3 : IsCoprime (3 : ℤ) (v ^ 2 + 3 * w ^ 2) :=
      (((Int.prime_three.coprime_iff_not_dvd).2 h3v).pow_right (n := 2)).add_mul_left_right (w ^ 2)
    have hcw : IsCoprime w (v ^ 2 + 3 * w ^ 2) := by
      have := (hcvw.symm.pow_right (n := 2)).add_mul_left_right (3 * w)
      rwa [show v ^ 2 + w * (3 * w) = v ^ 2 + 3 * w ^ 2 by ring] at this
    have hc9 : IsCoprime (9 * w) (v ^ 2 + 3 * w ^ 2) := by
      have := (hc3.pow_left (m := 2)).mul_left hcw
      norm_num at this
      exact this
    obtain ⟨⟨P, hP⟩, ⟨Q, hQ⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd hc9 (by decide) hz'
    obtain ⟨s, t, hs, ht⟩ := cube_form_int (u := v) (v := w) (q := Q)
      (by have := hcuv.symm; convert this using 1)
      (by obtain ⟨m, hm⟩ := hodd; exact ⟨m - w, by omega⟩) hQ
    have hst : IsCoprime s t := by
      obtain ⟨a, b, h⟩ := hcvw
      exact ⟨a * (s ^ 2 - 9 * t ^ 2) + 3 * b * s * t, -3 * b * t ^ 2, by
        rw [hs, ht] at h; linear_combination h⟩
    have h2 : ¬ (2 : ℤ) ∣ s + t := by
      rintro ⟨m, hm⟩
      refine two_not_dvd_of_coprime hcvw ⟨s * (s - 3 * t) * (m + t), ?_⟩
        ⟨3 * t * (s - t) * m, ?_⟩
      · rw [hs]; linear_combination (s * (s - 3 * t)) * hm
      · rw [ht]; linear_combination (3 * t * (s - t)) * hm
    obtain ⟨m, hm⟩ : Odd (s + t) := Int.not_even_iff_odd.1 (fun h ↦ h2 (even_iff_two_dvd.1 h))
    have h3P : (3 : ℤ) ∣ P := by
      apply Int.prime_three.dvd_of_dvd_pow (n := 3)
      rw [← hP]; exact ⟨3 * w, by ring⟩
    obtain ⟨P', rfl⟩ := h3P
    have hprod : t * ((s - t) * (s + t)) = P' ^ 3 := by
      have : 27 * (t * ((s - t) * (s + t))) = 27 * P' ^ 3 := by
        linear_combination hP - 9 * ht
      linarith
    obtain ⟨a, b, hab⟩ := hst
    have c1 : IsCoprime t (s - t) := ⟨a + b, a, by linear_combination hab⟩
    have c2 : IsCoprime t (s + t) := ⟨b - a, a, by linear_combination hab⟩
    have c3 : IsCoprime (s - t) (s + t) :=
      ⟨-m * (a - b), 1 - m * (a + b), by linear_combination hm - 2 * m * hab⟩
    obtain ⟨⟨α, hα⟩, ⟨β, hβ⟩, ⟨γ, hγ⟩⟩ := cube_parts c1 c2 c3 hprod
    have hlt : α.natAbs < n := by
      rw [← hn]
      refine natAbs_lt (u := 3 * w) (W := (3 * w) ^ 2 + 3 * v ^ 2) hu0 ?_ hW hz
      rw [← hα]; exact ⟨9 * (s ^ 2 - t ^ 2), by rw [ht]; ring⟩
    have hco : IsCoprime γ (-β) := by
      rw [IsCoprime.neg_right_iff]
      rw [hβ, hγ] at c3
      exact ((IsCoprime.pow_iff (by norm_num) (by norm_num)).1 c3).symm
    rcases ih _ hlt γ (-β) α rfl hco (by linear_combination hβ + 2 * hα - hγ) with h | h
    · apply hv0
      have : s = 0 := by
        have : γ ^ 3 = - β ^ 3 := by rw [h]; ring
        linarith
      rw [hs, this]; ring
    · apply hw0
      have : t = 0 := by
        have : γ ^ 3 = β ^ 3 := by rw [show γ = β by linarith]
        linarith
      rw [ht, this]; ring
  · have hc3 : IsCoprime u (3 * v) :=
      ((Int.prime_three.coprime_iff_not_dvd).2 h3).symm.mul_right hcuv
    have hcu : IsCoprime u (u ^ 2 + 3 * v ^ 2) := by
      have := ((((Int.prime_three.coprime_iff_not_dvd).2 h3).symm.mul_right
        (hcuv.pow_right (n := 2)))).add_mul_left_right u
      rwa [show 3 * v ^ 2 + u * u = u ^ 2 + 3 * v ^ 2 by ring] at this
    obtain ⟨⟨P, hP⟩, ⟨Q, hQ⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd hcu (by decide) hz
    obtain ⟨s, t, hs, ht⟩ := cube_form_int hc3 hodd hQ
    have hst : IsCoprime s t := by
      obtain ⟨a, b, h⟩ := hcuv
      exact ⟨a * (s ^ 2 - 9 * t ^ 2) + 3 * b * s * t, -3 * b * t ^ 2, by
        rw [hs, ht] at h; linear_combination h⟩
    have h3s : ¬ (3 : ℤ) ∣ s := by
      rintro ⟨k, hk⟩
      exact h3 ⟨9 * k ^ 3 - 9 * k * t ^ 2, by rw [hs, hk]; ring⟩
    have h2 : ¬ (2 : ℤ) ∣ s + t := by
      rintro ⟨m, hm⟩
      refine two_not_dvd_of_coprime hcuv ⟨s * (s - 3 * t) * (m + t), ?_⟩
        ⟨3 * t * (s - t) * m, ?_⟩
      · rw [hs]; linear_combination (s * (s - 3 * t)) * hm
      · rw [ht]; linear_combination (3 * t * (s - t)) * hm
    obtain ⟨m, hm⟩ : Odd (s + t) := Int.not_even_iff_odd.1 (fun h ↦ h2 (even_iff_two_dvd.1 h))
    obtain ⟨a, b, hab⟩ := ((Int.prime_three.coprime_iff_not_dvd).2 h3s).symm.mul_right hst
    have c1 : IsCoprime s (s - 3 * t) := ⟨a + b, -b, by linear_combination hab⟩
    have c2 : IsCoprime s (s + 3 * t) := ⟨a - b, b, by linear_combination hab⟩
    have c3 : IsCoprime (s - 3 * t) (s + 3 * t) :=
      ⟨1 - (m - 2 * t) * (a - b), -(m - 2 * t) * (a + b), by
        linear_combination hm - 2 * (m - 2 * t) * hab⟩
    obtain ⟨⟨α, hα⟩, ⟨β, hβ⟩, ⟨γ, hγ⟩⟩ := cube_parts c1 c2 c3 (by rw [← hP, hs]; ring)
    have hlt : α.natAbs < n := by
      rw [← hn]
      refine natAbs_lt hu0 ?_ hW hz
      rw [← hα]; exact ⟨s ^ 2 - 9 * t ^ 2, by rw [hs]; ring⟩
    have hco : IsCoprime β γ := by
      rw [hβ, hγ] at c3
      exact (IsCoprime.pow_iff (by norm_num) (by norm_num)).1 c3
    rcases ih _ hlt β γ α rfl hco (by linear_combination 2 * hα - hβ - hγ) with h | h
    · apply hv0
      have : t = 0 := by
        have : β ^ 3 = γ ^ 3 := by rw [h]
        linarith
      rw [ht, this]; ring
    · apply hu0
      have : s = 0 := by
        have : γ ^ 3 = - β ^ 3 := by rw [show γ = -β by linarith]; ring
        linarith
      rw [hs, this]; ring


/-- If `a³ + c³ = 2b³` in natural numbers with `a > 0`, then `a = c`. -/
theorem eq_of_cube_add_cube {a b c : ℕ} (ha : 0 < a) (h : a ^ 3 + c ^ 3 = 2 * b ^ 3) : a = c := by
  obtain ⟨g, a', c', hg, hcop, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left c ha)
  have hgb : g ∣ b := by
    obtain ⟨d, g₁, b₁, hd, hcop', rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left b hg)
    have h1 : g₁ ^ 3 ∣ 2 * b₁ ^ 3 := by
      refine Nat.dvd_of_mul_dvd_mul_right (pow_pos hd 3) ⟨a' ^ 3 + c' ^ 3, ?_⟩
      linear_combination h.symm
    have h2 : g₁ ^ 3 ∣ 2 := (Nat.Coprime.pow 3 3 hcop').dvd_of_dvd_mul_right h1
    have h3 : g₁ ^ 3 ≤ 2 := Nat.le_of_dvd (by norm_num) h2
    have h4 : g₁ ≤ 1 := by
      by_contra h5
      have : 2 ^ 3 ≤ g₁ ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    obtain rfl : g₁ = 1 := by
      rcases Nat.eq_zero_or_pos g₁ with h0 | h0
      · subst h0; simp at hg
      · omega
    exact ⟨b₁, by ring⟩
  obtain ⟨b', rfl⟩ := hgb
  have h' : a' ^ 3 + c' ^ 3 = 2 * b' ^ 3 := by
    have : (a' ^ 3 + c' ^ 3) * g ^ 3 = (2 * b' ^ 3) * g ^ 3 := by linear_combination h
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hg 3) this
  have hz := descent _ (a' : ℤ) c' b' rfl (Nat.isCoprime_iff_coprime.2 hcop) (by exact_mod_cast h')
  rcases hz with hz | hz
  · rw [show a' = c' by exact_mod_cast hz]
  · have : a' = 0 := by omega
    subst this; simp at ha

end ThreeCubes

open ThreeCubes in
/-- **Three cubes in arithmetic progression** (Euler). For `x, y > 0`, the numbers `x`, `x + y`,
`x + 2y` are not all cubes. -/
theorem threeCubesInAP : ThreeCubesInAP := by
  intro x y hx hy h
  obtain ⟨a, ha⟩ := h 0 (by norm_num)
  obtain ⟨b, hb⟩ := h 1 (by norm_num)
  obtain ⟨c, hc⟩ := h 2 (by norm_num)
  have hpos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0; simp at ha; omega
    · exact h0
  have := eq_of_cube_add_cube hpos (b := b) (c := c) (by linarith)
  subst this
  omega

end Erdos672Proof
