import Mathlib

namespace OMA.TatamiCompositions

def bump : List ℕ → List ℕ
  | [] => []
  | a :: tail => (a+1) :: tail

def comps : ℕ → List (List ℕ)
  | 0 => [[]]
  | 1 => [[1]]
  | k+2 => (comps (k+1)).map (1 :: ·) ++ (comps (k+1)).map bump

def headSum (s : List (List ℕ)) : ℕ := (s.map fun c => c.headD 0).sum
def weight (c : List ℕ) : ℕ := (c.map fun a => a^2).sum
def squares (s : List (List ℕ)) : ℕ := (s.map weight).sum

lemma nonempty_comp (k : ℕ) : [] ∉ comps (k+1) := by
  induction k with
  | zero => simp [comps]
  | succ k ih =>
    simp only [comps, List.mem_append, List.mem_map, not_or]
    constructor
    · simp
    · rintro ⟨c,hc,h⟩
      cases c with
      | nil => exact ih hc
      | cons a tail => simp [bump] at h

lemma comp_count (k : ℕ) : (comps (k+1)).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [comps, ih, pow_succ, Nat.mul_two]

lemma head_step (s : List (List ℕ)) (hs : [] ∉ s) :
    headSum (s.map (1 :: ·) ++ s.map bump) = headSum s + 2*s.length := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    cases c with
    | nil => exact (hs (by simp)).elim
    | cons a tail =>
      have h := ih (fun hm => hs (by simp [hm]))
      simp only [List.map_cons, List.cons_append, headSum, List.map_append, List.sum_append,
        List.headD_cons, bump, List.sum_cons, List.length_cons, List.map_map] at h ⊢
      omega

lemma squares_step (s : List (List ℕ)) (hs : [] ∉ s) :
    squares (s.map (1 :: ·) ++ s.map bump) =
      2*squares s + 2*headSum s + 2*s.length := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    cases c with
    | nil => exact (hs (by simp)).elim
    | cons a tail =>
      have h := ih (fun hm => hs (by simp [hm]))
      simp only [List.map_cons, List.cons_append, squares, headSum, weight, List.map_append,
        List.sum_append, List.headD_cons, bump, List.sum_cons, List.length_cons, List.map_map,
        one_pow] at h ⊢
      nlinarith

lemma leading_total (k : ℕ) : headSum (comps (k+1)) + 1 = 2 * 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [comps, head_step _ (nonempty_comp k), comp_count k, pow_succ]
    omega

/-- The closed form, written without subtraction or negative coefficients. -/
theorem square_total (k : ℕ) : squares (comps (k+1)) + 2^k = 3*k*2^k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [comps, squares_step _ (nonempty_comp k), comp_count k, pow_succ]
    have h := leading_total k
    nlinarith


def IsComposition (n : ℕ) (c : List ℕ) : Prop := c.sum = n ∧ ∀ a ∈ c, 0 < a

lemma mem_comps_succ (k : ℕ) (c : List ℕ) :
    c ∈ comps (k+1) ↔ IsComposition (k+1) c := by
  induction k generalizing c with
  | zero =>
    cases c with
    | nil => simp [comps, IsComposition]
    | cons a tail =>
      constructor
      · simp [comps, IsComposition]
        rintro rfl rfl
        simp
      · rintro ⟨h, hp⟩
        have ha := hp a (by simp)
        have hz : tail.sum = 0 := by simp at h; omega
        have ht : tail = [] := by
          cases tail with
          | nil => rfl
          | cons x xs =>
            have hx := hp x (by simp)
            simp at hz
            omega
        subst tail
        simp at h
        simp [comps, h]
  | succ k ih =>
    rw [comps, List.mem_append, List.mem_map, List.mem_map]
    constructor
    · rintro (⟨l,hl,rfl⟩ | ⟨l,hl,rfl⟩)
      · obtain ⟨h,hp⟩ := (ih l).mp hl
        refine ⟨by simp [h]; omega, ?_⟩
        simpa using hp
      · have hh := (ih l).mp hl
        cases l with
        | nil => simp [IsComposition] at hh
        | cons a tail =>
          obtain ⟨h,hp⟩ := hh
          refine ⟨by simp [bump] at h ⊢; omega, ?_⟩
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · omega
          · exact hp b (List.mem_cons_of_mem _ hb)
    · rintro ⟨h,hp⟩
      cases c with
      | nil => simp at h
      | cons a tail =>
        have ha := hp a (by simp)
        simp only [List.sum_cons] at h
        by_cases e : a = 1
        · subst a
          left
          refine ⟨tail, (ih _).mpr ⟨by omega, ?_⟩, rfl⟩
          exact fun b hb => hp b (List.mem_cons_of_mem _ hb)
        · right
          refine ⟨(a-1)::tail, (ih _).mpr ⟨by simp; omega, ?_⟩, ?_⟩
          · intro b hb
            rcases List.mem_cons.mp hb with rfl | hb
            · omega
            · exact hp b (List.mem_cons_of_mem _ hb)
          · simp [bump, show a-1+1=a by omega]

lemma comps_nodup (k : ℕ) : (comps (k+1)).Nodup := by
  have inc : Function.Injective bump := by
    intro a b h
    cases a <;> cases b <;> simp_all [bump]
  induction k with
  | zero => simp [comps]
  | succ k ih =>
    rw [comps, List.nodup_append']
    refine ⟨ih.map (by simp [Function.Injective]), ih.map inc, ?_⟩
    apply List.disjoint_left.mpr
    intro c hc hc'
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
    obtain ⟨e, he, eq⟩ := List.mem_map.mp hc'
    cases e with
    | nil => simp [bump] at eq
    | cons a tail =>
      have pos := ((mem_comps_succ k _).mp he).2 a (by simp)
      simp [bump] at eq
      omega


lemma weight_sum_composition (k : ℕ) :
    ∑ c : Composition (k+1), weight c.blocks = squares (comps (k+1)) := by
  classical
  have bridge :
      (∑ c : Composition (k+1), weight c.blocks) =
        ∑ c ∈ (comps (k+1)).toFinset, weight c := by
    apply Finset.sum_nbij Composition.blocks
    · intro a _
      exact List.mem_toFinset.mpr ((mem_comps_succ k _).mpr ⟨a.blocks_sum, fun _ hx => a.blocks_pos hx⟩)
    · intro a _ b _ hx
      exact Composition.ext hx
    · intro c hc
      obtain ⟨h, hp⟩ := (mem_comps_succ k _).mp (List.mem_toFinset.mp hc)
      exact ⟨⟨c, fun hx => hp _ hx, h⟩, Finset.mem_univ _, rfl⟩
    · intro a _
      rfl
  rw [bridge, ← List.toFinset_eq (comps_nodup k)]
  rfl

/-- The composition count stated alongside the tatami enumeration. -/
theorem composition_square_total (k : ℕ) :
    (∑ c : Composition (k+1), (weight c.blocks : ℤ)) =
      (2 : ℤ)^k * (3*((k : ℤ)+1)-4) + 2 := by
  have h : ((squares (comps (k+1)) : ℕ) : ℤ) + (2 : ℤ)^k = 3*(k : ℤ)*2^k+2 := by
    exact_mod_cast square_total k
  rw [← Nat.cast_sum, weight_sum_composition]
  linarith

end OMA.TatamiCompositions
#print axioms OMA.TatamiCompositions.square_total
#print axioms OMA.TatamiCompositions.mem_comps_succ
#print axioms OMA.TatamiCompositions.comps_nodup
#print axioms OMA.TatamiCompositions.composition_square_total
