import Mathlib

/-!
# Rational square cubes in dimensions at most three

The concrete three-dimensional example is from Bremner, Elsholtz and Ulas,
*There are infinitely many Hilbert cubes of dimension 3 in the set of squares*,
arXiv:2604.05459v2, Section 1. Its eight vertices are distinct. Restricting
the coordinate set gives the exact rational existential assertion in every
smaller dimension, including dimension zero.
-/

namespace SquareCubes782

/-- The fixed-dimension assertion used in the assigned H2 statement. -/
def HasSquareCube (d : ℕ) : Prop :=
  ∃ (a : ℚ) (b : Fin d → ℚ), (∀ i : Fin d, b i ≠ 0) ∧
    ∀ s : Finset (Fin d), ∃ q : ℚ, q ^ 2 = a + ∑ i ∈ s, b i

/-- Restriction to a subset of generators preserves the square-cube property. -/
theorem HasSquareCube.of_le {d m : ℕ} (hdm : d ≤ m) (hm : HasSquareCube m) :
    HasSquareCube d := by
  obtain ⟨a, b, hb, hs⟩ := hm
  let e := Fin.castLEEmb hdm
  refine ⟨a, fun i => b (e i), fun i => hb (e i), ?_⟩
  intro s
  obtain ⟨q, hq⟩ := hs (s.map e)
  exact ⟨q, by simpa only [Finset.sum_map] using hq⟩

def generator (i : Fin 3) : ℚ := ![2400, 4389, 8736] i

/-- The eight square roots, indexed by the three membership bits. -/
private def root (s : Finset (Fin 3)) : ℚ :=
  if 0 ∈ s then
    if 1 ∈ s then (if 2 ∈ s then 125 else 83)
    else (if 2 ∈ s then 106 else 50)
  else
    if 1 ∈ s then (if 2 ∈ s then 115 else 67)
    else (if 2 ∈ s then 94 else 10)

private theorem root_check :
    ∀ s : Finset (Fin 3), root s ^ 2 = 100 + ∑ i ∈ s, generator i := by
  decide +kernel

theorem three_cube : HasSquareCube 3 := by
  refine ⟨100, generator, ?_, fun s => ⟨root s, root_check s⟩⟩
  intro i
  fin_cases i <;> norm_num [generator]

/-- The example is a proper cube: no two subsets give the same vertex. -/
theorem three_cube_distinct :
    Function.Injective (fun s : Finset (Fin 3) => 100 + ∑ i ∈ s, generator i) := by
  have h : ∀ s t : Finset (Fin 3),
      100 + ∑ i ∈ s, generator i = 100 + ∑ i ∈ t, generator i → s = t := by
    decide +kernel
  exact h

/-- Every dimension up to three satisfies the assigned existential assertion. -/
theorem small_square_cube (d : ℕ) (hd : d ≤ 3) : HasSquareCube d :=
  three_cube.of_le hd

#print axioms HasSquareCube.of_le
#print axioms three_cube
#print axioms three_cube_distinct
#print axioms small_square_cube

end SquareCubes782
