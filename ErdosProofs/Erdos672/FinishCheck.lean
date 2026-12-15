/-
Copyright 2026 Bruce Lee.
Released under the Apache License, Version 2.0.
-/
module

public import ErdosProofs.Erdos672.Align

@[expose] public section
/-! Last projection: the inferred 19-column has at most one residue class of support. -/
namespace Joined
open Cube1873 CubeScan
set_option maxHeartbeats 16000000
set_option maxRecDepth 4096

def total (p j : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (Nat.dist n j).factorization p + total p j n

def C (k p j i : ℕ) : ℕ :=
  if j = k then 0 else if i = j then (2 * total p j k)%3 else (Nat.dist i j).factorization p % 3

def high (k p j : ℕ) : Bool := j == k || j+p < k || p ≤ j

def R (k z a u v x y t i : ℕ) :=
  (shift 1873 114 z i + 2*C k 2 a i + C k 37 u i + C k 43 v i +
    2*C k 3 x i + C k 7 y i + C k 41 t i)%3

def single (z : ℕ) (r : ℕ → ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | i+1,b => if i == z || r i == 0 then single z r i b else
    (b == 19 || i%19 == b) && single z r i (i%19)

def result (k z x y t : ℕ) (r : ℕ → ℕ) : Bool :=
  let j := min z k
  each (fun i => i == z || (r i == C k 19 j i &&
    (C k 3 x i == C k 3 j i || ((i == 1 || i == 42) && i%5 != (if z = 1873 then 44 else z)%5)))) k &&
  (!each (fun i => i == z || C k 3 x i == C k 3 j i) k ||
    each (fun i => i == z || (C k 7 y i == C k 7 j i && C k 41 t i == C k 41 j i)) k)

def seed (z : ℕ) := if z == 1873 || (18 ≤ z && z ≤ 25) then 19 else z%19

def lastCheck (k z a u v : ℕ) (ok : Bool) :=
  each (fun x => res k 9 x != (if z = 1873 then 9 else z%9) ||
    each (fun y => (z != 1873 && res k 7 y != z%7) ||
      each (fun t => !high k 41 t ||
        let r := R k z a u v x y t
        !single z r k (seed z) || (ok && result k z x y t r)) (k+1)) (k+1)) (k+1)

def usualCheck (k : ℕ) := each (fun j => lastCheck k (if j = k then 1873 else j) j j j true) (k+1)

theorem usual44 : usualCheck 44 = true := by decide +kernel
theorem usual43 : usualCheck 43 = true := by decide +kernel
theorem usual42 : usualCheck 42 = true := by decide +kernel
theorem usual41 : usualCheck 41 = true := by decide +kernel
theorem usual40 : usualCheck 40 = true := by decide +kernel
theorem usual39 : usualCheck 39 = true := by decide +kernel

theorem extra1 : lastCheck 44 11 43 44 0 false = true := by decide +kernel
theorem extra2 : lastCheck 44 21 5 37 43 false = true := by decide +kernel
theorem extra3 : lastCheck 44 22 38 6 0 false = true := by decide +kernel
theorem extra4 : lastCheck 44 32 0 44 43 false = true := by decide +kernel

lemma usual {k z : ℕ} (lo : 39 ≤ k) (hi : k ≤ 44) (hz : z < k ∨ z = 1873) :
    lastCheck k z (min z k) (min z k) (min z k) true = true := by
  have h : usualCheck k = true := by
    interval_cases k
    · exact usual39
    · exact usual40
    · exact usual41
    · exact usual42
    · exact usual43
    · exact usual44
  unfold usualCheck at h
  have e := each_spec h (show min z k < k+1 by omega)
  rw [show (if min z k = k then 1873 else min z k) = z by split <;> omega] at e
  exact e
end Joined
