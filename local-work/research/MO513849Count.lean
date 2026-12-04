import OMAStatements.S_mo_513849

open OMA.S_mo_513849
open scoped BigOperators
namespace PaletteRamsey

abbrev Word (k : ℕ) := Fin k → Fin 3
def palette {k : ℕ} (u : Word k) : Finset (Fin k) := Finset.univ.filter (fun i => u i = 2)
def layer (k t : ℕ) := {u : Word k // (palette u).card = t}

private def fillPalette {k : ℕ} (s : Finset (Fin k)) (f : {i // i ∉ s} → Fin 2) :
    Word k := fun i => if h : i ∈ s then 2 else (f ⟨i, h⟩).castSucc

private theorem palette_fillPalette {k : ℕ} (s : Finset (Fin k))
    (f : {i // i ∉ s} → Fin 2) : palette (fillPalette s f) = s := by
  ext i
  by_cases hi : i ∈ s
  · simp [palette, fillPalette, hi]
  · have hn : (f ⟨i, hi⟩).castSucc ≠ (2 : Fin 3) := Fin.castSucc_ne_last _
    simp [palette, fillPalette, hi, hn]

private def lowColor {k : ℕ} (u : Word k) (i : {i // i ∉ palette u}) : Fin 2 :=
  ⟨(u i).val, by
    have hn : u i ≠ 2 := by simpa [palette] using i.property
    have ht := (u i).isLt
    have : (u i).val ≠ 2 := fun h => hn (Fin.ext h)
    omega⟩

private theorem fillPalette_lowColor {k : ℕ} (u : Word k) :
    fillPalette (palette u) (lowColor u) = u := by
  funext i
  by_cases h : i ∈ palette u
  · have hi : u i = 2 := by simpa [palette] using h
    simp [fillPalette, h, hi]
  · simp [fillPalette, h, lowColor]

theorem layer_card (k t : ℕ) : Nat.card (layer k t) = k.choose t * 2 ^ (k-t) := by
  classical
  let S := {s : Finset (Fin k) // s.card = t}
  let C (s : S) := {i : Fin k // i ∉ s.val} → Fin 2
  let fill : (Σ s : S, C s) → layer k t := fun ⟨s,f⟩ =>
    ⟨fillPalette s.val f, by rw [palette_fillPalette, s.property]⟩
  have hfill : Function.Bijective fill := by
    constructor
    · rintro ⟨s,f⟩ ⟨s',g⟩ heq
      have hu : fillPalette s.val f = fillPalette s'.val g := congrArg Subtype.val heq
      have hs : s = s' := Subtype.ext (by simpa only [palette_fillPalette] using congrArg palette hu)
      subst s'
      have hf : f = g := by
        funext i
        apply Fin.ext
        have := congrArg (fun (u : Word k) => (u i).val) hu
        simpa [fillPalette, i.property] using this
      subst g
      rfl
    · rintro ⟨u, hu⟩
      exact ⟨⟨⟨palette u, hu⟩, lowColor u⟩, Subtype.ext (fillPalette_lowColor u)⟩
  have hC (s : S) : Nat.card (C s) = 2 ^ (k-t) := by
    change Nat.card ({i : Fin k // i ∉ s.val} → Fin 2) = _
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_subtype_compl]
    simp [s.property]
  rw [← Nat.card_congr (Equiv.ofBijective fill hfill), Nat.card_sigma]
  simp only [hC, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change Fintype.card {s : Finset (Fin k) // s.card = t} * _ = _
  rw [Fintype.card_finset_len, Fintype.card_fin]

theorem exists_large_layer (k : ℕ) : ∃ t ≤ k, 3 ^ k ≤ (k+1) * Nat.card (layer k t) := by
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image (Finset.range (k + 1))
    (fun i => Nat.card (layer k i)) (by simp)
  refine ⟨t, Nat.le_of_lt_succ (Finset.mem_range.mp ht), ?_⟩
  calc
    3 ^ k = ∑ i ∈ Finset.range (k + 1), Nat.card (layer k i) := by
      simpa [layer_card, mul_comm] using (add_pow (1 : ℕ) 2 k)
    _ ≤ ∑ _i ∈ Finset.range (k + 1), Nat.card (layer k t) :=
      Finset.sum_le_sum hmax
    _ = _ := by simp
end PaletteRamsey
