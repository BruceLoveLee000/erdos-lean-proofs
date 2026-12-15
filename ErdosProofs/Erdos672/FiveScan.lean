/-
Copyright 2026 Bruce Lee.
Released under the Apache License, Version 2.0.
-/
module

public import ErdosProofs.Erdos672.CubeStage

@[expose] public section
/-! The 373 test sees 5 but not 7 or 41. Test shifts off rows 1 and 42. -/
namespace CubeScan

def lift5 (b : ℕ → Bool) (i : ℕ) : Bool := b i || b (i+5) || b (i+10) || b (i+15)

def triple5 (j z c : ℕ) : Bool :=
  (j == z && c == 0) || scan (lift5 (bad 373 284 j z c)) 2 5 3

def check5 : Bool :=
  each (fun x => each (fun z => each (triple5 (if x = 44 then 373 else x) z) 3) 374) 45

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 4096 in
theorem check373 : check5 = true := by decide +kernel
end CubeScan
