import Mathlib

namespace GramRoot

/-- Integer coordinates for twice a root in the standard Euclidean model of E₈. -/
abbrev E8Double := Fin 8 → ℤ

/-- All permutations of (±1, ±1, 0, 0, 0, 0, 0, 0), in doubled coordinates. -/
def e8IntegralRoots : List E8Double := do
  let i ← List.finRange 8
  let j ← List.finRange 8
  guard (i < j)
  let a ← ([2, -2] : List ℤ)
  let b ← ([2, -2] : List ℤ)
  return fun k => if k = i then a else if k = j then b else 0

/-- The set bits give the positions of the minus signs in a half-integral root. -/
def e8HalfRoots : List E8Double := do
  let mask ← List.range 256
  guard (((List.range 8).countP mask.testBit) % 2 = 0)
  return fun k => if mask.testBit k.val then -1 else 1

def e8Roots : List E8Double := e8IntegralRoots ++ e8HalfRoots

/-- Pairing with e₆ + e₇ (zero-based indices), after undoing the doubling. -/
def e8Pair7 (v : E8Double) : ℤ := (v 6 + v 7) / 2

/-- Pairing with e₆ - e₇ (zero-based indices), after undoing the doubling. -/
def e8Pair8 (v : E8Double) : ℤ := (v 6 - v 7) / 2

set_option maxRecDepth 10000 in
theorem e8_root_counts :
    e8IntegralRoots.length = 112 ∧ e8HalfRoots.length = 128 ∧ e8Roots.length = 240 := by
  decide +kernel

/-- Reading the doubled coordinates as base-five digits gives an integer label. -/
private def e8Label (v : E8Double) : ℤ :=
  (List.finRange 8).foldl (fun n i => 5 * n + (v i + 2)) 0

set_option maxRecDepth 10000 in
theorem e8_roots_nodup : e8Roots.Nodup := by
  apply List.Nodup.of_map e8Label
  decide +kernel

set_option maxRecDepth 10000 in
theorem e8_pairings_exact :
    e8Roots.all (fun v =>
      2 * e8Pair7 v == v 6 + v 7 && 2 * e8Pair8 v == v 6 - v 7) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem e8_fibre_counts :
    e8Roots.countP (fun v => e8Pair7 v == 0 && e8Pair8 v % 2 == 0) = 62 ∧
    e8Roots.countP (fun v => e8Pair7 v == 0 && e8Pair8 v % 2 == 1) = 64 ∧
    e8Roots.countP (fun v => e8Pair7 v != 0 && e8Pair8 v != 0) = 48 := by
  decide +kernel

end GramRoot
