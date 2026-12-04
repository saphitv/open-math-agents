import Mathlib

namespace OMA.S_mo_301381

abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Round (n : ℕ) := Finset (Edge n)

def edges (n : ℕ) : Finset (Edge n) := Finset.univ.filter (fun e => e.1 < e.2)

def pairMask {n : ℕ} (f : Fin n → Fin n) : Round n :=
  (edges n).filter (fun e => f e.1 = f e.2)

abbrev Schedule (n : ℕ) := Finset (Round n)

def IsKlatsch {n : ℕ} (K : Schedule n) : Prop :=
  (∀ r ∈ K, ∃ f : Fin n → Fin n, pairMask f = r) ∧
  ∀ e ∈ edges n, ∃! r, r ∈ K ∧ e ∈ r

/-- Relabel genuine unordered pairs and keep all unused encodings fixed. -/
def moveEdge {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) : Edge n :=
  if e.1 < e.2 then (min (σ e.1) (σ e.2), max (σ e.1) (σ e.2)) else e

def moveRound {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : Round n) : Round n :=
  r.image (moveEdge σ)

def relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (K : Schedule n) : Schedule n :=
  K.image (moveRound σ)

private theorem moveEdge_one {n : ℕ} (e : Edge n) : moveEdge 1 e = e := by
  rcases e with ⟨i,j⟩
  by_cases h : i < j
  · simp [moveEdge, h, min_eq_left h.le, max_eq_right h.le]
  · simp [moveEdge, h]

private theorem moveEdge_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (e : Edge n) :
    moveEdge (σ * τ) e = moveEdge σ (moveEdge τ e) := by
  rcases e with ⟨i,j⟩
  by_cases h : i < j
  · rcases lt_or_gt_of_ne (τ.injective.ne h.ne) with h' | h'
    · simp [moveEdge, h, h', min_eq_left h'.le, max_eq_right h'.le, Equiv.Perm.mul_apply]
    · simp [moveEdge, h, h', min_eq_right h'.le, max_eq_left h'.le, Equiv.Perm.mul_apply,
        min_comm, max_comm]
  · simp [moveEdge, h]

private theorem moveEdge_inj {n : ℕ} (σ : Equiv.Perm (Fin n)) : Function.Injective (moveEdge σ) := by
  intro i j hij
  have h := congrArg (moveEdge σ⁻¹) hij
  simpa only [← moveEdge_mul, inv_mul_cancel, moveEdge_one] using h

private theorem moveRound_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (r : Round n) :
    moveRound (σ * τ) r = moveRound σ (moveRound τ r) := by
  simp only [moveRound, Finset.image_image, Function.comp_def]
  exact Finset.image_congr fun x _ => moveEdge_mul σ τ x

private theorem moveRound_one {n : ℕ} (r : Round n) : moveRound 1 r = r := by
  rw [moveRound, show moveEdge (1 : Equiv.Perm (Fin n)) = id from funext moveEdge_one, Finset.image_id]

theorem relabel_one {n : ℕ} (K : Schedule n) : relabel 1 K = K := by
  rw [relabel, show moveRound (1 : Equiv.Perm (Fin n)) = id from funext moveRound_one, Finset.image_id]

theorem relabel_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (K : Schedule n) :
    relabel (σ * τ) K = relabel σ (relabel τ K) := by
  simp only [relabel, Finset.image_image, Function.comp_def]
  exact Finset.image_congr fun x _ => moveRound_mul σ τ x

private theorem moveRound_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) (r : Round n) :
    moveEdge σ e ∈ moveRound σ r ↔ e ∈ r := by
  constructor
  · intro he
    obtain ⟨d,hd,hde⟩ := Finset.mem_image.mp he
    simpa only [← moveEdge_inj σ hde] using hd
  · exact Finset.mem_image_of_mem _

private theorem moveEdge_valid {n : ℕ} (σ : Equiv.Perm (Fin n)) {e : Edge n} :
    moveEdge σ e ∈ edges n ↔ e ∈ edges n := by
  rcases e with ⟨i,j⟩
  by_cases h : i < j
  · rcases lt_or_gt_of_ne (σ.injective.ne h.ne) with h' | h'
    · simp [moveEdge, edges, h, h', min_eq_left h'.le, max_eq_right h'.le]
    · simp [moveEdge, edges, h, h', min_eq_right h'.le, max_eq_left h'.le]
  · simp [moveEdge, edges, h]

private theorem moveEdge_pairMask {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → Fin n)
    (e : Edge n) : moveEdge σ e ∈ pairMask (f ∘ σ.symm) ↔ e ∈ pairMask f := by
  rcases e with ⟨i,j⟩
  by_cases h : i < j
  · rcases lt_or_gt_of_ne (σ.injective.ne h.ne) with h' | h'
    · simp [pairMask, edges, moveEdge, h, h', min_eq_left h'.le, max_eq_right h'.le]
    · simp [pairMask, edges, moveEdge, h, h', min_eq_right h'.le, max_eq_left h'.le, eq_comm]
  · simp [pairMask, edges, moveEdge, h]

private theorem moveRound_mask {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → Fin n) :
    moveRound σ (pairMask f) = pairMask (f ∘ σ.symm) := by
  ext e
  obtain ⟨e,rfl⟩ : ∃ d, moveEdge σ d = e := ⟨moveEdge σ⁻¹ e, by
    simp only [← moveEdge_mul, mul_inv_cancel, moveEdge_one]⟩
  rw [moveRound_mem, moveEdge_pairMask]

theorem isKlatsch_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) {K : Schedule n}
    (hK : IsKlatsch K) : IsKlatsch (relabel σ K) := by
  constructor
  · intro r hr
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨f,rfl⟩ := hK.1 t ht
    exact ⟨_,(moveRound_mask σ f).symm⟩
  · intro e he
    obtain ⟨d,rfl⟩ : ∃ d, moveEdge σ d = e := ⟨moveEdge σ⁻¹ e, by
      simp only [← moveEdge_mul, mul_inv_cancel, moveEdge_one]⟩
    obtain ⟨r, ⟨hr,hd⟩, hu⟩ := hK.2 d ((moveEdge_valid σ).mp he)
    refine ⟨moveRound σ r, ⟨Finset.mem_image_of_mem _ hr, (moveRound_mem σ d r).mpr hd⟩, ?_⟩
    rintro t ⟨ht,het⟩
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ht
    exact congrArg (moveRound σ) (hu q ⟨hq,(moveRound_mem σ d q).mp het⟩)

end OMA.S_mo_301381

#print axioms OMA.S_mo_301381.isKlatsch_relabel
#print axioms OMA.S_mo_301381.relabel_one
#print axioms OMA.S_mo_301381.relabel_mul
