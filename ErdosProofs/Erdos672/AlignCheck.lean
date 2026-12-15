/-
Copyright 2026 Bruce Lee.
Released under the Apache License, Version 2.0.
-/
module

public import ErdosProofs.Erdos672.Cube1873

@[expose] public section
/-! A finite disagreement test for 52 shortlisted shifts. -/
namespace Joined
open CubeScan Cube1873

def xs (z : ℕ) := if z < 44 then z%8 else 8
def cs (z : ℕ) := if z < 44 || z == 1873 then 0 else 1
def ws (z : ℕ) := if z < 44 then z else if z = 1873 then 163 else z-855
def num (t : ℕ) := if t < 44 then t else if t = 51 then 1873 else t+911
def forced (z i : ℕ) := bitAt (xs z) 8 i 2 + bitAt (xs z) 8 i 4
def mark (z w d i : ℕ) : Bool :=
  i%8 != xs z && i != w &&
    (forced z i + cs z + shift 1873 114 z i + d + shift 163 104 w i)%3 != 0
def checkZ (t : ℕ) :=
  let z := num t
  each (fun w => each (fun d => (w == ws z && d == cs z) || scan (mark z w d) 7 20 4) 3) 164
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
theorem alignCheck : each checkZ 52 = true := by decide +kernel
end Joined
