import OMAReductions.R_Schinzel_schinzel_conjecture_R1
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.ChineseRemainder

namespace OMA.SchinzelShift

open Polynomial
open scoped BigOperators

private theorem bunyakovsky_taylor {f : ℤ[X]} (hf : BunyakovskyCondition f) (a : ℤ) :
    BunyakovskyCondition (taylor a f) := by
  unfold BunyakovskyCondition at hf ⊢
  refine ⟨?_, ?_, ?_⟩
  · simpa only [degree_taylor] using hf.1
  · change Irreducible ((taylorEquiv a) f)
    exact (MulEquiv.irreducible_iff (taylorEquiv a)).2 hf.2.1
  · simpa only [leadingCoeff_taylor] using hf.2.2

private noncomputable def shiftEmbedding (b : ℕ) : ℤ[X] ↪ ℤ[X] :=
  ⟨taylor (b : ℤ), taylor_injective _⟩

/-- Translation by a natural number preserves local admissibility. -/
theorem schinzel_shift {fs : Finset ℤ[X]} (hs : SchinzelCondition fs) (b : ℕ) :
    SchinzelCondition (fs.map (shiftEmbedding b)) := by
  intro p hp
  obtain ⟨n, hn⟩ := hs p hp
  let k := n + (p - 1) * b
  have hkn : k + b = n + p * b := by
    dsimp only [k]
    rw [add_assoc, show (p - 1) * b + b = ((p - 1) + 1) * b by
      simp only [Nat.add_mul, one_mul], Nat.sub_add_cancel hp.one_le]
  have hcast : (k : ℤ) + (b : ℤ) = (n : ℤ) + (p : ℤ) * (b : ℤ) := by exact_mod_cast hkn
  refine ⟨k, ?_⟩
  intro g hg hdiv
  obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp hg
  change (p : ℤ) ∣ (taylor (b : ℤ) f).eval (k : ℤ) at hdiv
  rw [taylor_eval] at hdiv
  have hx : (p : ℤ) ∣ (k : ℤ) + (b : ℤ) - (n : ℤ) := ⟨b, by rw [hcast]; ring⟩
  have hd := dvd_trans hx (sub_dvd_eval_sub ((k : ℤ) + (b : ℤ)) (n : ℤ) f)
  exact hn f hf (by simpa only [sub_sub_cancel] using dvd_sub hdiv hd)

/-- It suffices to find one simultaneous prime witness for each admissible
nontrivial family. Translation then produces witnesses above any bound. -/
theorem h2_iff_one_prime_witness : OMA.R_Schinzel_schinzel_conjecture_R1.H2 ↔
    ∀ fs : Finset ℤ[X], (∀ f ∈ fs, BunyakovskyCondition f) → SchinzelCondition fs →
      ¬ (fs.card ≤ 1 ∧ ∀ f ∈ fs, f.natDegree = 1) →
      ∃ n : ℕ, ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime := by
  constructor
  · intro h fs hb hs ht
    exact (Set.infinite_coe_iff.mp (h fs hb hs ht)).nonempty
  · intro h fs hb hs ht
    rw [Set.infinite_coe_iff, Set.infinite_iff_exists_gt]
    intro N
    let b := N + 1
    let gs := fs.map (shiftEmbedding b)
    have hbg : ∀ g ∈ gs, BunyakovskyCondition g := by
      intro g hg
      obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp hg
      exact bunyakovsky_taylor (hb f hf) (b : ℤ)
    have htg : ¬ (gs.card ≤ 1 ∧ ∀ g ∈ gs, g.natDegree = 1) := by
      rintro ⟨hcard, hdeg⟩
      apply ht
      refine ⟨by simpa only [gs, Finset.card_map] using hcard, ?_⟩
      intro f hf
      have he := hdeg (shiftEmbedding b f) (Finset.mem_map.mpr ⟨f, hf, rfl⟩)
      change (taylor (b : ℤ) f).natDegree = 1 at he
      simpa only [natDegree_taylor] using he
    obtain ⟨n, hn⟩ := h gs hbg (schinzel_shift hs b) htg
    refine ⟨n + b, ?_, by dsimp only [b]; omega⟩
    intro f hf
    have he := hn (shiftEmbedding b f) (Finset.mem_map.mpr ⟨f, hf, rfl⟩)
    change ((taylor (b : ℤ) f).eval (n : ℤ)).natAbs.Prime at he
    simpa only [taylor_eval, Nat.cast_add] using he

/-- Every finite set of primes can be avoided on one whole arithmetic progression. -/
theorem schinzel_finite_avoidance {fs : Finset ℤ[X]} (hs : SchinzelCondition fs)
    (ps : Finset ℕ) (hp : ∀ p ∈ ps, p.Prime) :
    let M := ∏ p ∈ ps, p
    ∃ r : ℕ, r < M ∧ ∀ k p : ℕ, p ∈ ps → ∀ f ∈ fs,
      ¬(p : ℤ) ∣ f.eval ((M * k + r : ℕ) : ℤ) := by
  classical
  choose residue hres using fun p hp' => hs p (hp p hp')
  let a (p : ℕ) := if h : p ∈ ps then residue p h else 0
  have hnonzero : ∀ p ∈ ps, p ≠ 0 := fun p hp' => (hp p hp').ne_zero
  have hcop : (ps : Set ℕ).Pairwise Nat.Coprime := by
    intro p hps q hqs hne
    exact (Nat.coprime_primes (hp p hps) (hp q hqs)).2 hne
  let r := Nat.chineseRemainderOfFinset a id ps hnonzero hcop
  let M := ∏ p ∈ ps, p
  refine ⟨r, Nat.chineseRemainderOfFinset_lt_prod a id hnonzero hcop, ?_⟩
  intro k p hps f hf hdiv
  change (p : ℤ) ∣ f.eval ((M * k + r : ℕ) : ℤ) at hdiv
  have hMp : p ∣ M := Finset.dvd_prod_of_mem id hps
  have hmod : Nat.ModEq M (M * k + r) r := Nat.ModEq.modulus_mul_add
  have hrp : Nat.ModEq p r (a p) := r.property p hps
  have hmodp := (hmod.of_dvd hMp).trans hrp
  have hx : (p : ℤ) ∣ ((M * k + r : ℕ) : ℤ) - (residue p hps : ℤ) := by
    simpa only [a, dif_pos hps] using hmodp.symm.dvd
  have hd := dvd_trans hx (sub_dvd_eval_sub ((M * k + r : ℕ) : ℤ) (residue p hps : ℤ) f)
  exact hres p hps f hf (by simpa only [sub_sub_cancel] using dvd_sub hdiv hd)

end OMA.SchinzelShift

#print axioms OMA.SchinzelShift.schinzel_shift
#print axioms OMA.SchinzelShift.h2_iff_one_prime_witness
#print axioms OMA.SchinzelShift.schinzel_finite_avoidance
