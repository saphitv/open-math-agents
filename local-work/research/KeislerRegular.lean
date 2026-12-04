import Mathlib

/-!
Regular ultrapowers in the comparison of first-order theories. The input definition of
regularity is from @joce (Left to Solve board note #548678). The size formula and saturation
results are classical. For their mathematical context see H. J. Keisler, The Ultraproduct
Construction, sections 9–10, and M. Malliaris and S. Shelah, Constructing regular ultrafilters
from a model-theoretic point of view. The full classification is a separate open problem.
-/

namespace KeislerOrder

universe u
open Filter

-- From @joce, task-board note #548678.
def IsRegular {I : Type u} (D : Ultrafilter I) : Prop :=
  ∃ A : I → Set I, (∀ i, A i ∈ (D : Filter I)) ∧
    ∀ j, {i | j ∈ A i}.Finite

theorem exists_regular (I : Type u) [Infinite I] : ∃ D : Ultrafilter I, IsRegular D := by
  classical
  let e : Finset I ≃ I := (Cardinal.eq.mp (Cardinal.mk_finset_of_infinite I)).some
  let U := Ultrafilter.of (atTop : Filter (Finset I))
  refine ⟨U.map e, fun i => {j | i ∈ e.symm j}, ?_, fun j => (e.symm j).finite_toSet⟩
  intro i
  apply Ultrafilter.mem_map.mpr
  apply Ultrafilter.of_le
  apply eventually_atTop.mpr
  refine ⟨{i}, fun s hs => ?_⟩
  change i ∈ e.symm (e s)
  simpa using hs (Finset.mem_singleton_self i)

theorem mk_regular_ultrapower {I M : Type u} [Infinite M] {D : Ultrafilter I} (hD : IsRegular D) :
    Cardinal.mk ((D : Filter I).Product (fun _ => M)) = Cardinal.mk (I → M) := by
  classical
  refine le_antisymm Cardinal.mk_quotient_le ?_
  obtain ⟨A, hA, hf⟩ := hD
  let S (j : I) := {i : I | j ∈ A i}
  let (j : I) : Fintype (S j) := (hf j).fintype
  have small (j : I) : Cardinal.mk (S j → M) ≤ Cardinal.mk M := by
    simpa [Cardinal.mk_arrow, Cardinal.mk_fintype (S j)] using
      (Cardinal.power_nat_le (n := Fintype.card (S j)) (Cardinal.aleph0_le_mk M))
  let code (j : I) : (S j → M) ↪ M := ((Cardinal.le_def _ _).mp (small j)).some
  let encode (f : I → M) (j : I) := code j (fun t => f t.val)
  apply Cardinal.mk_le_of_injective (f := fun f => (↑(encode f) : (D : Filter I).Product (fun _ => M)))
  intro f g he
  have heq : ∀ᶠ j in (D : Filter I), encode f j = encode g j := Quotient.exact he
  funext i
  obtain ⟨j, hfg, hij⟩ := (heq.and (hA i)).exists
  exact congrFun ((code j).injective hfg) ⟨i, hij⟩

/-- A regularizing family whose finite intersections only contain indices at which all the
corresponding requirements can be met simultaneously. -/
def HasDistribution {I : Type*} {M : Type*} (D : Ultrafilter I) (P : I → I → M → Prop) : Prop :=
  ∃ B : I → Set I, (∀ i, B i ∈ (D : Filter I)) ∧ (∀ j, {i | j ∈ B i}.Finite) ∧
    ∀ (s : Finset I) (j : I), (∀ i ∈ s, j ∈ B i) → ∃ m : M, ∀ i ∈ s, P i j m

theorem eventually_realized_iff_distribution {I M : Type*} {D : Ultrafilter I} (hD : IsRegular D)
    (P : I → I → M → Prop) :
    (∃ f : I → M, ∀ i, ∀ᶠ j in (D : Filter I), P i j (f j)) ↔ HasDistribution D P := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨A, hA, hfin⟩ := hD
    refine ⟨fun i => A i ∩ {j | P i j (f j)}, fun i => inter_mem (hA i) (hf i),
      fun j => (hfin j).subset (fun _ h => h.1), ?_⟩
    exact fun s j hj => ⟨f j, fun i hi => (hj i hi).2⟩
  · rintro ⟨B, hB, hfin, h⟩
    have hx (j : I) : ∃ m : M, ∀ i, j ∈ B i → P i j m := by
      obtain ⟨m, hm⟩ := h (hfin j).toFinset j (fun i hi => (hfin j).mem_toFinset.mp hi)
      exact ⟨m, fun i hi => hm i ((hfin j).mem_toFinset.mpr hi)⟩
    choose f hf using hx
    exact ⟨f, fun i => Filter.mem_of_superset (hB i) (fun j hj => hf j i hj)⟩

open FirstOrder FirstOrder.Language

/-- Łoś’s theorem with the unknown separated from the represented parameters. -/
theorem los_with_parameters {I M β : Type*} {L : Language} [L.Structure M] [Nonempty M]
    (D : Ultrafilter I) (φ : L.Formula (Option β)) (p : β → I → M) (f : I → M) :
    φ.Realize (fun b => b.elim (↑f : (D : Filter I).Product (fun _ => M))
      (fun k => (p k : (D : Filter I).Product (fun _ => M)))) ↔
    ∀ᶠ j in (D : Filter I), φ.Realize (fun b => b.elim (f j) (fun k => p k j)) := by
  let q (b : Option β) := b.elim f p
  have h₁ : (fun b : Option β => (↑(q b) : (D : Filter I).Product (fun _ => M))) =
      (fun b => b.elim (↑f : (D : Filter I).Product (fun _ => M))
        (fun k => (p k : (D : Filter I).Product (fun _ => M)))) := by funext b; cases b <;> rfl
  have h₂ (j : I) : (fun b : Option β => q b j) =
      (fun b => b.elim (f j) (fun k => p k j)) := by funext b; cases b <;> rfl
  simpa only [h₁, h₂] using
    (Ultraproduct.realize_formula_cast (M := fun _ : I => M) (u := D) φ q)

/-- The same test for first-order formulas with arbitrary parameters in an ultrapower.
The coordinate `none` is the unknown, and `some b` is the parameter represented by `p b`. -/
theorem realize_iff_distribution {I M β : Type*} {L : Language} [L.Structure M] [Nonempty M]
    {D : Ultrafilter I} (hD : IsRegular D) (φ : I → L.Formula (Option β)) (p : β → I → M) :
    (∃ x : (D : Filter I).Product (fun _ => M),
      ∀ i, (φ i).Realize (fun b => b.elim x (fun k => (p k : (D : Filter I).Product (fun _ => M))))) ↔
    HasDistribution D (fun i j m => (φ i).Realize (fun b => b.elim m (fun k => p k j))) := by
  rw [← eventually_realized_iff_distribution hD]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨f, rfl⟩ := Quotient.exists_rep x
    exact ⟨f, fun i => (los_with_parameters D (φ i) p f).mp (hx i)⟩
  · rintro ⟨f, hf⟩
    exact ⟨↑f, fun i => (los_with_parameters D (φ i) p f).mpr (hf i)⟩

/-- Every countable finitely satisfiable list of unary conditions with parameters in the
ultrapower itself is realized when the ultrafilter is regular on the natural numbers. -/
theorem realize_countable_type {M β : Type*} {L : Language} [L.Structure M] [Nonempty M]
    {D : Ultrafilter ℕ} (hD : IsRegular D) (φ : ℕ → L.Formula (Option β)) (p : β → ℕ → M)
    (h : ∀ n : ℕ, ∃ x : (D : Filter ℕ).Product (fun _ => M), ∀ i ≤ n,
      (φ i).Realize (fun b => b.elim x (fun k => (p k : (D : Filter ℕ).Product (fun _ => M)))) ) :
    ∃ x : (D : Filter ℕ).Product (fun _ => M), ∀ i,
      (φ i).Realize (fun b => b.elim x (fun k => (p k : (D : Filter ℕ).Product (fun _ => M)))) := by
  classical
  let P (i j : ℕ) (m : M) := (φ i).Realize (fun b => b.elim m (fun k => p k j))
  have localWitness (n : ℕ) : ∀ᶠ j in (D : Filter ℕ), ∃ m, ∀ i ≤ n, P i j m := by
    obtain ⟨x, hx⟩ := h n
    obtain ⟨f, rfl⟩ := Quotient.exists_rep x
    have hfinite : ∀ᶠ j in (D : Filter ℕ), ∀ i ∈ Finset.range (n+1), P i j (f j) :=
      (eventually_all_finset _).mpr fun i hi =>
        (los_with_parameters D (φ i) p f).mp (hx i (by simpa using hi))
    exact hfinite.mono fun j hj => ⟨f j, fun i hi => hj i (by simpa using hi)⟩
  apply (realize_iff_distribution hD φ p).mpr
  obtain ⟨A, hA, hfin⟩ := hD
  let B (i : ℕ) := A i ∩ {j | ∃ m, ∀ k ≤ i, P k j m}
  refine ⟨B, fun i => inter_mem (hA i) (localWitness i), fun j => (hfin j).subset (fun _ h => h.1), ?_⟩
  intro s j hj
  by_cases hs : s.Nonempty
  · obtain ⟨m, hm⟩ := (hj (s.max' hs) (s.max'_mem hs)).2
    exact ⟨m, fun i hi => hm i (s.le_max' i hi)⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-- Goodness at the successor of the index cardinal, in its normalized finite-set form. -/
def IsGood {I : Type*} (D : Ultrafilter I) : Prop := by
  classical
  exact ∀ F : Finset I → Set I, F ∅ = Set.univ → Antitone F → (∀ s, F s ∈ (D : Filter I)) →
    ∃ G : Finset I → Set I, G ∅ = Set.univ ∧ (∀ s, G s ∈ (D : Filter I)) ∧
      (∀ s, G s ⊆ F s) ∧ ∀ s t, G (s ∪ t) = G s ∩ G t

theorem distribution_of_good {I M : Type*} [Nonempty M] {D : Ultrafilter I}
    (hD : IsRegular D) (hg : IsGood D) (P : I → I → M → Prop)
    (h : ∀ s : Finset I, ∀ᶠ j in (D : Filter I), ∃ m, ∀ i ∈ s, P i j m) :
    HasDistribution D P := by
  classical
  let F (s : Finset I) := {j : I | ∃ m, ∀ i ∈ s, P i j m}
  have hF : Antitone F := fun _ _ hst _ ⟨m, hm⟩ => ⟨m, fun i hi => hm i (hst hi)⟩
  obtain ⟨G, h0, hmem, href, hmul⟩ := hg F (by ext; simp [F]) hF h
  obtain ⟨A, hA, hfin⟩ := hD
  let B (i : I) := A i ∩ G {i}
  refine ⟨B, fun i => inter_mem (hA i) (hmem _), fun j => (hfin j).subset (fun _ h => h.1), ?_⟩
  intro s j hj
  apply href s
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert i s hi ih =>
    rw [Finset.insert_eq, hmul]
    exact ⟨(hj i (Finset.mem_insert_self _ _)).2, ih (fun k hk => hj k (Finset.mem_insert_of_mem hk))⟩

/-- For a good regular ultrafilter every finitely satisfiable family of index-cardinally many
unary formulas with parameters from the ultrapower is realized. -/
theorem realize_type_of_good {I M β : Type*} {L : Language} [L.Structure M] [Nonempty M]
    {D : Ultrafilter I} (hD : IsRegular D) (hg : IsGood D) (φ : I → L.Formula (Option β))
    (a : β → (D : Filter I).Product (fun _ => M))
    (h : ∀ s : Finset I, ∃ x : (D : Filter I).Product (fun _ => M),
      ∀ i ∈ s, (φ i).Realize (fun b => b.elim x a)) :
    ∃ x : (D : Filter I).Product (fun _ => M), ∀ i, (φ i).Realize (fun b => b.elim x a) := by
  classical
  choose p hp using fun k => Quotient.exists_rep (a k)
  have ha : a = fun k => (p k : (D : Filter I).Product (fun _ => M)) := funext fun k => (hp k).symm
  rw [ha] at h ⊢
  apply (realize_iff_distribution hD φ p).mpr
  apply distribution_of_good hD hg
  intro s
  obtain ⟨x, hx⟩ := h s
  obtain ⟨f, rfl⟩ := Quotient.exists_rep x
  have hfin : ∀ᶠ j in (D : Filter I), ∀ i ∈ s,
      (φ i).Realize (fun b => b.elim (f j) (fun k => p k j)) :=
    (eventually_all_finset _).mpr fun i hi => (los_with_parameters D (φ i) p f).mp (hx i hi)
  exact hfin.mono fun j hj => ⟨f j, hj⟩

#print axioms exists_regular
#print axioms mk_regular_ultrapower
#print axioms realize_iff_distribution
#print axioms realize_countable_type
#print axioms realize_type_of_good
end KeislerOrder
