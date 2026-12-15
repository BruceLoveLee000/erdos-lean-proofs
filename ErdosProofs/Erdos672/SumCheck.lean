/-
Copyright 2026 Bruce Lee.
Released under the Apache License, Version 2.0.
-/
module

public import ErdosProofs.Erdos672.FinishCheck

@[expose] public section
/-! Classify five columns by the sum of the two aligned projections. -/
namespace Joined
open CubeScan Cube1873
set_option maxHeartbeats 30000000
set_option maxRecDepth 4096

def testRow (k z a b d u v i : ℕ) :=
  i == z || (a == 45 && i%8 == xs z) ||
   (cs z + shift 1873 114 z i + cs z + shift 163 104 (ws z) i +
     (if a = 45 then forced z i else C k 2 a i) + C k 11 b i + C k 29 d i +
     C k 37 u i + 2*C k 43 v i)%3 == 0

def test (k z a b d u v p : ℕ) :=
  each (fun t => testRow k z a b d u v (k-p+t)) (min k p - (k-p))

def same (k z p a b : ℕ) := each (fun i => i == z || C k p a i == C k p b i) k

def standard (k z a b d u v : ℕ) :=
  let j := min z k
  same k z 2 a j && same k z 11 b j && same k z 29 d j && same k z 37 u j && same k z 43 v j

def special (k z a b d u v w s x y t l : ℕ) :=
  k == 44 && z == w && same k z 2 a s && same k z 11 b x && same k z 29 d y && same k z 37 u t && same k z 43 v l

def allowed (k z a b d u v : ℕ) :=
  (z < k || z == 1873) && (standard k z a b d u v ||
  special k z a b d u v 11 43 0 11 44 0 || special k z a b d u v 21 5 43 44 37 43 ||
  special k z a b d u v 22 38 0 44 6 0 || special k z a b d u v 32 0 43 32 44 43)

def sumCheck (k : ℕ) := each (fun n =>
  let z := num n
  each (fun b => !test k z 45 b k k k 29 ||
   each (fun d => !high k 29 d || !test k z 45 b d k k 37 ||
    each (fun a => res k 8 a != xs z || !test k z a b d k k 37 ||
     each (fun u => !high k 37 u || !test k z a b d u k 43 ||
      each (fun v => !high k 43 v || !test k z a b d u v 44 ||
        allowed k z a b d u v) (k+1)) (k+1)) (k+1)) (k+1)) (k+1)) 52

theorem sum44 : sumCheck 44 = true := by decide +kernel
theorem sum39 : sumCheck 39 = true := by decide +kernel
theorem sum40 : sumCheck 40 = true := by decide +kernel
theorem sum41 : sumCheck 41 = true := by decide +kernel
theorem sum42 : sumCheck 42 = true := by decide +kernel
theorem sum43 : sumCheck 43 = true := by decide +kernel
lemma checked {k : ℕ} (lo : 39 ≤ k) (hi : k ≤ 44) : sumCheck k = true := by
  interval_cases k
  · exact sum39
  · exact sum40
  · exact sum41
  · exact sum42
  · exact sum43
  · exact sum44
end Joined
