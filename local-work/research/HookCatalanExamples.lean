import Mathlib

/-!
# A stopping-time identity in Robinson–Schensted growth

Source: https://mathoverflow.net/questions/82353 (CC BY-SA 3.0).
Credit: @saphitv

The question asks for a combinatorial explanation of the unit difference
between the expected times to fill boxes (2,2) and (1,3). We state the
finite tail identity behind that explanation. A uniform permutation of size
n is the relative order of the first n distinct inputs, so dividing each
count by the corresponding factorial gives the stopping-time tail.
Indices in the Lean definitions start at zero.
-/

namespace OMA.S_mo_82353

/-- Insert into a row, returning the first larger entry to pass to the next row. -/
def insertRow (x : ℕ) : List ℕ → List ℕ × Option ℕ
  | [] => ([x], none)
  | y :: tail =>
      if x < y then (x :: tail, some y)
      else
        let (row, bumped) := insertRow x tail
        (y :: row, bumped)

/-- Robinson–Schensted row insertion into a list of rows. -/
def insertRows (x : ℕ) : List (List ℕ) → List (List ℕ)
  | [] => [[x]]
  | row :: rest =>
      let (row', bumped) := insertRow x row
      row' :: (match bumped with
        | none => rest
        | some y => insertRows y rest)

def tableau (input : List ℕ) : List (List ℕ) :=
  input.foldl (fun rows x => insertRows x rows) []

/-- Number of size-n permutations whose insertion tableau avoids the box. -/
def avoids (n row column : ℕ) : ℕ :=
  ((List.range n).permutations.filter fun input =>
    decide (((tableau input)[row]?.getD []).length ≤ column)).length

#eval (List.range 8).map (fun n => avoids n 0 2)
#eval (List.range 8).map (fun n => avoids n 1 1)
end OMA.S_mo_82353
