import Mathlib

namespace TwoQueues

theorem hit_residue {n d : ℕ} (hn : 0 < n) (hd : Nat.Coprime d n) (i : ℕ)
    (j : Fin n) : ∃ r : Fin n, (i + r.val * d) % n = j.val := by
  let visit (r : Fin n) : Fin n := ⟨(i + r.val * d) % n, Nat.mod_lt _ hn⟩
  have hinj : Function.Injective visit := by
    intro x y h
    have he : i + x.val * d ≡ i + y.val * d [MOD n] := congrArg Fin.val h
    have hxy := Nat.ModEq.cancel_right_of_coprime hd.symm (he.add_left_cancel' i)
    exact Fin.ext (by simpa only [Nat.ModEq, Nat.mod_eq_of_lt x.isLt,
      Nat.mod_eq_of_lt y.isLt] using hxy)
  obtain ⟨r, hr⟩ := Finite.surjective_of_injective hinj j
  exact ⟨r, congrArg Fin.val hr⟩

theorem trade_before {a d n i r : ℕ} (hi : i < d) (hda : d ≤ a) (hr : r+1 < n) :
    i + r*d < a*(n-1) := by
  calc
    i + r * d < d + r * d := Nat.add_lt_add_right hi _
    _ = d * (r + 1) := by ring
    _ ≤ a * (n - 1) := Nat.mul_le_mul hda (by omega)

end TwoQueues
