/-
Copyright 2026 Bruce Lee.
Released under the Apache License, Version 2.0.
-/
module

public import ErdosProofs.Erdos672.Cover

@[expose] public section
/-! Off-puncture cubic shifts have distance at least three on one of two short intervals. -/
namespace CubeScan

def trit (q g x : ℕ) : ℕ :=
  if x^(q/3)%q = 1 then 0 else if x^(q/3)%q = g then 1 else 2

def shift (q g z i : ℕ) : ℕ :=
  if z = q then 0 else trit q g ((i+q-z)%q)

def bad (q g j z c i : ℕ) : Bool :=
  i != j && i != z && shift q g j i != (c + shift q g z i)%3

def scan (b : ℕ → Bool) (s : ℕ) : ℕ → ℕ → Bool
  | 0, r => r == 0
  | n+1, r => if r = 0 then true else scan b s n (if b (s+n) then r-1 else r)

def each (b : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => b n && each b n

def triple (q g j z c : ℕ) : Bool :=
  (j == z && c == 0) || scan (bad q g j z c) 0 13 3 || scan (bad q g j z c) 13 13 3

def check (q g : ℕ) : Bool :=
  each (fun x => each (fun z => each (triple q g (if x = 44 then q else x) z) 3) (q+1)) 45

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
theorem check61 : check 61 47 = true := by decide +kernel
theorem check67 : check 67 37 = true := by decide +kernel
theorem check103 : check 103 46 = true := by decide +kernel
theorem check193 : check 193 84 = true := by decide +kernel
end CubeScan
