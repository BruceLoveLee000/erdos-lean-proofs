/-
Copyright 2026 Bruce Lee.
Released under the Apache License, Version 2.0.
-/
module

public import ErdosProofs.Erdos672.Sieve

@[expose] public section

/-! Bit-parallel middle rows of the 1873 cube test. Bit z represents a possible shift;
bit 1873 represents the constant case. -/
namespace Cube1873

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def pack (f : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m+1, t => (if f t then 1 else 0) ||| (pack f m (t+1) <<< 1)

def digit (n : ℕ) : ℕ :=
  let w := n^624 % 1873
  if w == 1 then 0 else if w == 114 then 1 else 2

def matchesAt (c t : ℕ) : Bool := t % 1873 == 0 || digit t == c

/-- Branch before packing so kernel evaluation can share the three closed words. -/
def table (c : ℕ) : ℕ :=
  if c == 0 then pack (matchesAt 0) 3746 0
  else if c == 1 then pack (matchesAt 1) 3746 0
  else pack (matchesAt 2) 3746 0

theorem table_eq (c : ℕ) (hc : c < 3) : table c = pack (matchesAt c) 3746 0 := by
  interval_cases c <;> rfl

def full : ℕ := 2^1874-1

def trit (x y c i : ℕ) : ℕ :=
  ((if x < 8 && x%2 == i%2 then 1 else 0) +
   (if x < 8 && x%4 == i%4 then 1 else 0) +
   (if y < 9 && y%3 == i%3 then 1 else 0) + 3 - c) % 3

def row (x y c a i : ℕ) : ℕ :=
  if 36 < i || i%7 == a || i%8 == x || i%9 == y then full else
  let v := trit x y c i
  ((table v >>> (1873-i)) &&& (2^1873-1)) ||| (if v == 0 then 2^1873 else 0)

/-- First component: all pairs agree. Second: one mod-19 pair may disagree. -/
def dp (r : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (full,full)
  | m+1 =>
    let t := r (m+7) &&& r (m+26)
    let h := dp r m
    (h.1 &&& t, h.1 ||| (h.2 &&& t))

def predict (x y c a b : ℕ) : ℕ :=
  if c == 0 then
    pack (fun z => z%8 == x && z%9 == y && z%7 == a &&
        ((18 ≤ z && z ≤ 25) || z%19 == b)) 44 0 |||
      (if x == 8 && y == 9 then 2^1873 else 0)
  else if c == 1 && x == 8 then
    pack (fun z => (z-950)%9 == y && (z-954)%7 == a && (z-946)%19 == b) 7 955 <<< 955
  else 0

def allN (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | m+1 => f m && allN f m

def checkX (x : ℕ) : Bool := allN (fun y => allN (fun c => allN (fun a =>
  let r := row x y c a
  (dp r 19).2 == 0 || allN (fun b =>
    let m := (dp (fun i => if i%19 == b then full else r i) 19).1
    m &&& predict x y c a b == m) 20) 8) 3) 10

theorem verified : allN checkX 9 = true := by decide +kernel

end Cube1873
