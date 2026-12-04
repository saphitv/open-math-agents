import Mathlib

namespace OMA.BicycleTorsion

open QuotientAddGroup

variable {A : Type*} [AddCommGroup A]
variable (L : A →+ A)

abbrev Critical := A ⧸ L.range

/-- The class of a half-firing is killed by two. -/
lemma half_firing_two_torsion {s a : A} (ha : L s = 2 • a) :
    2 • (a : Critical L) = 0 := by
  change 2 • (mk' L.range a) = 0
  rw [← map_nsmul]
  exact (eq_zero_iff _).mpr ⟨s, ha⟩

/-- The half-firing lift identifies two inputs exactly when they agree mod 2. -/
lemma half_firing_eq_iff (hL : Function.Injective L)
    (h2 : Function.Injective (fun a : A => 2 • a))
    {s t a b : A} (hs : L s = 2 • a) (ht : L t = 2 • b) :
    (a : Critical L) = (b : Critical L) ↔ ∃ z : A, s - t = 2 • z := by
  rw [eq_iff_sub_mem]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, hL ?_⟩
    rw [map_sub, map_nsmul, hs, ht, hz, nsmul_sub]
  · rintro ⟨z, hz⟩
    refine ⟨z, h2 ?_⟩
    change 2 • L z = 2 • (a - b)
    rw [nsmul_sub, ← hs, ← ht, ← map_sub, hz, map_nsmul]

/-- Every class killed by two is the class of a half-firing. -/
lemma half_firing_surj (c : Critical L) (hc : 2 • c = 0) :
    ∃ s a : A, L s = 2 • a ∧ (a : Critical L) = c := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective c
  change 2 • (mk' L.range a) = 0 at hc
  rw [← map_nsmul] at hc
  obtain ⟨s, hs⟩ := (eq_zero_iff _).mp hc
  exact ⟨s, a, hs, rfl⟩

/-- Addition respects the lift, including when the input vector is replaced
by any other lift of its mod-2 class. -/
lemma half_firing_add {s t a b : A} (hs : L s = 2 • a) (ht : L t = 2 • b) :
    L (s+t) = 2 • (a+b) ∧
    ((a+b : A) : Critical L) = (a : Critical L) + (b : Critical L) := by
  exact ⟨by rw [map_add, hs, ht, nsmul_add], map_add (mk' L.range) a b⟩

end OMA.BicycleTorsion


namespace OMA.BicycleTorsion

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
variable (tail head : E → V)

def fireVec (a : V → ℤ) (v : V) : ℤ :=
  ∑ e : E, (a (tail e) - a (head e)) *
    ((if tail e = v then 1 else 0) - (if head e = v then 1 else 0))

lemma firing_energy (a : V → ℤ) :
    (∑ v : V, a v * fireVec tail head a v) =
      ∑ e : E, (a (tail e) - a (head e)) ^ 2 := by
  classical
  simp only [fireVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp_rw [← mul_assoc, mul_comm (a _) (a (tail e) - a (head e)), mul_assoc,
    ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  simp [pow_two]

/-- Extend a vector off the root by zero. -/
def rootedLift (root : V) (a : {v : V // v ≠ root} → ℤ) (v : V) : ℤ :=
  if h : v ≠ root then a ⟨v, h⟩ else 0

/-- Reduced integer Laplacian for an oriented edge list. Parallel edges
are counted separately and the orientation does not affect the map. -/
def rootedFiring (root : V) : ({v : V // v ≠ root} → ℤ) →+ ({v : V // v ≠ root} → ℤ) where
  toFun a v := fireVec tail head (rootedLift root a) v
  map_zero' := by ext v; simp [fireVec, rootedLift]
  map_add' a b := by
    ext v
    have h (w : V) : rootedLift root (a+b) w = rootedLift root a w + rootedLift root b w := by
      by_cases hw : w ≠ root <;> simp [rootedLift, hw]
    simp_rw [Pi.add_apply, fireVec, h]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring

lemma rootedFiring_injective {G : SimpleGraph V} (hG : G.Connected)
    (cover : ∀ ⦃v w⦄, G.Adj v w →
      ∃ e, (tail e = v ∧ head e = w) ∨ (tail e = w ∧ head e = v))
    (root : V) : Function.Injective (rootedFiring tail head root) := by
  apply (AddMonoidHom.ker_eq_bot_iff _).mp
  apply eq_bot_iff.mpr
  intro a ha
  change rootedFiring tail head root a = 0 at ha
  let u := rootedLift root a
  have hsum : ∑ e : E, (u (tail e) - u (head e)) ^ 2 = 0 := by
    rw [← firing_energy]
    apply Finset.sum_eq_zero
    intro v _
    by_cases hv : v = root
    · simp [u, rootedLift, hv]
    · have hz := congrFun ha ⟨v, hv⟩
      change fireVec tail head u v = 0 at hz
      simp [hz]
  have edges (e : E) : u (tail e) = u (head e) := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => sq_nonneg
      (u (tail e) - u (head e)))).mp hsum e (Finset.mem_univ e)
    have h' := mul_self_eq_zero.mp (by simpa only [pow_two] using h)
    omega
  have across {v w : V} (h : G.Adj v w) : u v = u w := by
    obtain ⟨e, h⟩ := cover h
    rcases h with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · simpa [hv, hw] using edges e
    · simpa [hv, hw] using (edges e).symm
  have along {v w : V} (p : G.Walk v w) : u v = u w := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (across h).trans ih
  change a = 0
  ext v
  obtain ⟨p⟩ := hG v.val root
  simpa [u, rootedLift, v.property] using along p

end OMA.BicycleTorsion


namespace OMA.BicycleTorsion

variable {V E : Type*} [DecidableEq V] [Fintype E]
variable (tail head : E → V)
variable (shore : V → Bool)

def indicator (v : V) : ℤ := if shore v then 1 else 0

/-- Firing the indicator of a shore contributes a signed unit across every
crossing edge, and zero across every other edge. -/
def firing (v : V) : ℤ :=
  ∑ e : E, (indicator shore (tail e) - indicator shore (head e)) *
    ((if tail e = v then 1 else 0) - (if head e = v then 1 else 0))

def incidentCut (v : V) : Finset E :=
  Finset.univ.filter fun e => (tail e = v ∨ head e = v) ∧ shore (tail e) ≠ shore (head e)

/-- Signs disappear modulo 2, leaving the parity of the incident cut edges. -/
lemma firing_cast (v : V) :
    (firing tail head shore v : ZMod 2) = ((incidentCut tail head shore v).card : ZMod 2) := by
  classical
  rw [firing, Int.cast_sum, Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [Nat.cast_one, incidentCut, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases ht : tail e = v <;> by_cases hh : head e = v
  · simp [ht, hh]
  · cases h₁ : shore (tail e) <;> cases h₂ : shore (head e) <;>
      rw [ht] at h₁ <;> norm_num [indicator, ht, hh, h₁, h₂] <;> decide
  · cases h₁ : shore (tail e) <;> cases h₂ : shore (head e) <;>
      rw [hh] at h₂ <;> norm_num [indicator, ht, hh, h₁, h₂] <;> decide
  · simp [ht, hh]

/-- A bicycle cut has an even firing vector, so it can be halved over ℤ. -/
lemma bicycle_firing_even (h : ∀ v, Even (incidentCut tail head shore v).card) :
    ∃ a : V → ℤ, ∀ v, firing tail head shore v = 2 • a v := by
  have hd (v : V) : (2 : ℤ) ∣ firing tail head shore v := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    rw [firing_cast]
    exact (ZMod.natCast_eq_zero_iff_even).mpr (h v)
  choose a ha using hd
  exact ⟨a, fun v => by simpa [nsmul_eq_mul] using ha v⟩

end OMA.BicycleTorsion

namespace OMA.BicycleTorsion

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
variable (tail head : E → V) (root : V)

/-- A cut represented by the shore avoiding the root, whose cut edges
have even degree at every vertex. -/
def RootBicycle := {s : V → Bool // s root = false ∧ ∀ v, Even (incidentCut tail head s v).card}

def shoreVec (s : V → Bool) (v : {v : V // v ≠ root}) : ℤ := indicator s v

abbrev reducedGroup := Critical (rootedFiring tail head root)

noncomputable def halfVec (s : RootBicycle tail head root) (v : {v : V // v ≠ root}) : ℤ :=
  rootedFiring tail head root (shoreVec root s.val) v / 2

omit [Fintype V] in
lemma halfVec_spec (s : RootBicycle tail head root) :
    rootedFiring tail head root (shoreVec root s.val) = 2 • halfVec tail head root s := by
  have hEq : rootedLift root (shoreVec root s.val) = indicator s.val := by
    funext v
    by_cases hv : v = root
    · subst v
      simp [rootedLift, indicator, s.property.1]
    · simp [rootedLift, shoreVec, hv]
  have hfire (v : {v : V // v ≠ root}) :
      rootedFiring tail head root (shoreVec root s.val) v = firing tail head s.val v := by
    change fireVec tail head (rootedLift root (shoreVec root s.val)) v = _
    rw [hEq]
    rfl
  obtain ⟨a, ha⟩ := bicycle_firing_even tail head s.val s.property.2
  funext v
  have he := ha v
  simp only [halfVec, Pi.smul_apply, hfire]
  rw [nsmul_eq_mul] at he ⊢
  omega

/-- The half-firing class of each bicycle lies in the two-torsion and
distinguishes the rooted shores when their edge list is connected. -/
noncomputable def bicycleToTorsion (s : RootBicycle tail head root) :
    {c : reducedGroup tail head root // 2 • c = 0} :=
  ⟨halfVec tail head root s, half_firing_two_torsion _ (halfVec_spec tail head root s)⟩

lemma bicycleToTorsion_injective {G : SimpleGraph V} (hG : G.Connected)
    (cover : ∀ ⦃v w⦄, G.Adj v w →
      ∃ e, (tail e = v ∧ head e = w) ∨ (tail e = w ∧ head e = v)) :
    Function.Injective (bicycleToTorsion tail head root) := by
  intro s t he
  have hinj : Function.Injective (fun a : {v : V // v ≠ root} → ℤ => 2 • a) := by
    intro a b h
    funext v
    have hv := congrFun h v
    simp only [Pi.smul_apply, nsmul_eq_mul] at hv
    omega
  obtain ⟨z, hz⟩ := (half_firing_eq_iff _ (rootedFiring_injective tail head hG cover root) hinj
    (halfVec_spec tail head root s) (halfVec_spec tail head root t)).mp
      (congrArg Subtype.val he)
  apply Subtype.ext
  funext v
  by_cases hv : v = root
  · subst v
    exact s.property.1.trans t.property.1.symm
  · have hval := congrFun hz ⟨v, hv⟩
    simp only [Pi.sub_apply, Pi.smul_apply, shoreVec, nsmul_eq_mul, indicator] at hval
    cases hs : s.val v <;> cases ht : t.val v <;> simp_all <;> omega

end OMA.BicycleTorsion
#print axioms OMA.BicycleTorsion.bicycleToTorsion_injective

namespace OMA.BicycleTorsion

open Finset

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
variable (tail head : E → V) (root : V)

lemma sum_fireVec_zero (a : V → ℤ) : ∑ v, fireVec tail head a v = 0 := by
  classical
  unfold fireVec
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  simp

/-- Every two-torsion class arises from a unique rooted bicycle. This proves
surjectivity by reducing the firing vector's input coordinatewise modulo 2. -/
lemma bicycleToTorsion_surjective {G : SimpleGraph V} (hG : G.Connected)
    (cover : ∀ ⦃v w⦄, G.Adj v w →
      ∃ e, (tail e = v ∧ head e = w) ∨ (tail e = w ∧ head e = v)) :
    Function.Surjective (bicycleToTorsion tail head root) := by
  intro c
  let L := rootedFiring tail head root
  obtain ⟨x, a, hx, ha⟩ := half_firing_surj L c.val c.property
  let s (v : V) : Bool := if h : v ≠ root then decide (x ⟨v,h⟩ % 2 = 1) else false
  have sr : s root = false := by simp [s]
  let z (v : {v : V // v ≠ root}) : ℤ := x v / 2
  have diff : x - shoreVec root s = 2 • z := by
    funext v
    simp only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, shoreVec, indicator]
    have hs : s v = decide (x v % 2 = 1) := dif_pos v.property
    simp only [hs, decide_eq_true_eq]
    dsimp [z]
    split <;> omega
  have half : L (shoreVec root s) = 2 • (a - L z) := by
    have h := congrArg L diff
    rw [map_sub, hx, map_nsmul] at h
    calc
      L (shoreVec root s) = 2 • a - (2 • a - L (shoreVec root s)) := by abel
      _ = 2 • (a - L z) := by rw [h, nsmul_sub]
  have lift : rootedLift root (shoreVec root s) = indicator s := by
    funext v
    by_cases hv : v = root
    · subst v
      simp [rootedLift, indicator, sr]
    · simp [rootedLift, shoreVec, hv]
  have evenOff (v : V) (hv : v ≠ root) : (fireVec tail head (indicator s) v : ZMod 2) = 0 := by
    have he := congrFun half ⟨v,hv⟩
    change fireVec tail head (rootedLift root (shoreVec root s)) v = 2 • (a ⟨v,hv⟩ - (L z) ⟨v,hv⟩) at he
    rw [lift] at he
    rw [he, nsmul_eq_mul]
    norm_num
    left
    decide
  have sum := congrArg (fun m : ℤ => (m : ZMod 2)) (sum_fireVec_zero tail head (indicator s))
  push_cast at sum
  have rootTerm : (fireVec tail head (indicator s) root : ZMod 2) = 0 := by
    have hsum : ∑ v ∈ (univ : Finset V).erase root, (fireVec tail head (indicator s) v : ZMod 2) = 0 :=
      sum_eq_zero fun v hv => evenOff v (mem_erase.mp hv).1
    have h := sum_erase_add (univ : Finset V) (fun v => (fireVec tail head (indicator s) v : ZMod 2))
      (mem_univ root)
    rwa [hsum, zero_add, sum] at h
  have ev (v : V) : Even (incidentCut tail head s v).card := by
    apply (ZMod.natCast_eq_zero_iff_even).mp
    rw [← firing_cast]
    change (fireVec tail head (indicator s) v : ZMod 2) = 0
    rcases eq_or_ne v root with rfl | hv
    · exact rootTerm
    · exact evenOff _ hv
  let b : RootBicycle tail head root := ⟨s, sr, ev⟩
  have h2 : Function.Injective (fun w : {v : V // v ≠ root} → ℤ => 2 • w) := by
    intro u v h
    funext w
    have hw := congrFun h w
    simp only [Pi.smul_apply, nsmul_eq_mul] at hw
    omega
  refine ⟨b, Subtype.ext ?_⟩
  change ((halfVec tail head root b : _) : reducedGroup tail head root) = c.val
  rw [← ha]
  symm
  apply (half_firing_eq_iff L (rootedFiring_injective tail head hG cover root) h2 hx
    (halfVec_spec tail head root b)).mpr
  exact ⟨z, diff⟩

end OMA.BicycleTorsion
#print axioms OMA.BicycleTorsion.bicycleToTorsion_surjective
