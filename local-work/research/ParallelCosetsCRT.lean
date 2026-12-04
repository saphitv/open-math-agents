import Mathlib

/-!
# Multiplication-coset covers and coprime factors

For any abelian group, the quotient by multiplication by two coprime
integers splits as the product of the two separate quotients. Finite
coset-cover bounds can therefore be multiplied and tested on factors.
-/

namespace BSDCoverCRT

open Submodule

variable (A : Type*) [AddCommGroup A]

/-- The subgroup of multiples, regarded as an integer submodule. -/
def multiples (n : ℕ) : Submodule ℤ A :=
  LinearMap.range ((n : ℤ) • (LinearMap.id : A →ₗ[ℤ] A))

private theorem mem_multiples {x : A} {n : ℕ} :
    x ∈ multiples A n ↔ ∃ y : A, n • y = x := by
  simp [multiples, LinearMap.mem_range]

private theorem cast_mul_mem {x : A} {m n : ℕ}
    (h : x ∈ multiples A (m*n)) :
    x ∈ multiples A m ∧ x ∈ multiples A n := by
  obtain ⟨y, hy⟩ := (mem_multiples A).mp h
  refine ⟨(mem_multiples A).mpr ⟨n • y, ?_⟩, (mem_multiples A).mpr ⟨m • y, ?_⟩⟩
  · rw [← mul_nsmul']
    exact hy
  · rw [← mul_nsmul', Nat.mul_comm n m]
    exact hy

private theorem bezout {m n : ℕ} (h : m.Coprime n) :
    ∃ a b : ℤ, a * (m : ℤ) + b * (n : ℤ) = 1 := by
  refine ⟨Nat.gcdA m n, Nat.gcdB m n, ?_⟩
  simpa [h.gcd_eq_one, mul_comm] using (Nat.gcd_eq_gcd_ab m n).symm

private theorem both_multiples {x : A} {m n : ℕ} (h : m.Coprime n)
    (hm : x ∈ multiples A m) (hn : x ∈ multiples A n) :
    x ∈ multiples A (m*n) := by
  obtain ⟨u, hu⟩ := (mem_multiples A).mp hm
  obtain ⟨v, hv⟩ := (mem_multiples A).mp hn
  obtain ⟨a, b, hab⟩ := bezout h
  refine (mem_multiples A).mpr ⟨a • v + b • u, ?_⟩
  calc
    (m*n) • (a • v + b • u)
        = (a * (m : ℤ)) • (n • v) + (b * (n : ℤ)) • (m • u) := by
            simp only [← natCast_zsmul, Nat.cast_mul]
            module
    _ = x := by rw [hu, hv, ← add_zsmul, hab, one_zsmul]

/-- The multiplication quotients satisfy the Chinese remainder theorem. -/
noncomputable def quotientMulEquiv {m n : ℕ} (h : m.Coprime n) :
    (A ⧸ multiples A (m*n)) ≃ₗ[ℤ] (A ⧸ multiples A m) × (A ⧸ multiples A n) := by
  let f : (A ⧸ multiples A (m*n)) →ₗ[ℤ] (A ⧸ multiples A m) × (A ⧸ multiples A n) :=
    (multiples A (m*n)).liftQ ((multiples A m).mkQ.prod (multiples A n).mkQ) (by
      intro x hx
      obtain ⟨hm, hn⟩ := cast_mul_mem A hx
      apply LinearMap.mem_ker.mpr
      exact Prod.ext ((Submodule.Quotient.mk_eq_zero _).mpr hm)
        ((Submodule.Quotient.mk_eq_zero _).mpr hn))
  have hf (x : A) :
      f (Submodule.Quotient.mk x) =
        (Submodule.Quotient.mk x, Submodule.Quotient.mk x) := rfl
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro q r hqr
    obtain ⟨x, rfl⟩ := (multiples A (m*n)).mkQ_surjective q
    obtain ⟨y, rfl⟩ := (multiples A (m*n)).mkQ_surjective r
    simp only [mkQ_apply, hf, Prod.mk.injEq] at hqr
    exact (Submodule.Quotient.eq _).mpr (both_multiples A h
      ((Submodule.Quotient.eq _).mp hqr.1) ((Submodule.Quotient.eq _).mp hqr.2))
  · rintro ⟨q, r⟩
    obtain ⟨x, rfl⟩ := (multiples A m).mkQ_surjective q
    obtain ⟨y, rfl⟩ := (multiples A n).mkQ_surjective r
    obtain ⟨a, b, hab⟩ := bezout h
    let z : A := (b * (n : ℤ)) • x + (a * (m : ℤ)) • y
    refine ⟨Submodule.Quotient.mk z, ?_⟩
    rw [hf]
    refine Prod.ext ((Submodule.Quotient.eq _).mpr ((mem_multiples A).mpr ⟨a • (y-x), ?_⟩))
      ((Submodule.Quotient.eq _).mpr ((mem_multiples A).mpr ⟨b • (x-y), ?_⟩))
    · calc
        m • (a • (y-x)) = z - ((a * (m : ℤ)) • x + (b * (n : ℤ)) • x) := by
          dsimp [z]
          simp only [← natCast_zsmul]
          module
        _ = z-x := by rw [← add_zsmul, hab, one_zsmul]
    · calc
        n • (b • (x-y)) = z - ((a * (m : ℤ)) • y + (b * (n : ℤ)) • y) := by
          dsimp [z]
          simp only [← natCast_zsmul]
          module
        _ = z-y := by rw [← add_zsmul, hab, one_zsmul]

/-- The number of cosets multiplies for coprime factors. -/
theorem quotient_card_mul {m n : ℕ} (h : m.Coprime n) :
    Nat.card (A ⧸ multiples A (m*n)) =
      Nat.card (A ⧸ multiples A m) * Nat.card (A ⧸ multiples A n) :=
  (Nat.card_congr (quotientMulEquiv A h).toEquiv).trans (Nat.card_prod _ _)

/-- This is the covering predicate in the rational elliptic-curve assignment. -/
def IsCover (n : ℕ) (R : Finset A) : Prop :=
  ∀ P : A, ∃ Q ∈ R, ∃ S : A, P = Q + n • S

private theorem representatives_surjective {n : ℕ} {R : Finset A}
    (h : IsCover A n R) :
    Function.Surjective (fun Q : R => (multiples A n).mkQ Q.1) := by
  intro q
  obtain ⟨P, rfl⟩ := (multiples A n).mkQ_surjective q
  obtain ⟨Q, hQ, S, hS⟩ := h P
  refine ⟨⟨Q, hQ⟩, ((Submodule.Quotient.eq _).mpr ((mem_multiples A).mpr ⟨S, ?_⟩)).symm⟩
  rw [hS]
  abel

/-- A finite cover has at least as many representatives as there are cosets. -/
theorem quotient_card_le {n : ℕ} {R : Finset A} (h : IsCover A n R) :
    Nat.card (A ⧸ multiples A n) ≤ R.card := by
  classical
  simpa [Nat.card_eq_fintype_card (α := ↥R)] using
    Nat.card_le_card_of_surjective _ (representatives_surjective A h)

/-- Every finite quotient has a cover of the smallest possible size. -/
theorem exists_exact_cover (n : ℕ) [Finite (A ⧸ multiples A n)] :
    ∃ R : Finset A, IsCover A n R ∧ R.card = Nat.card (A ⧸ multiples A n) := by
  classical
  let : Fintype (A ⧸ multiples A n) := Fintype.ofFinite _
  let f (q : A ⧸ multiples A n) : A :=
    Classical.choose ((multiples A n).mkQ_surjective q)
  have hf (q : A ⧸ multiples A n) : (multiples A n).mkQ (f q) = q :=
    Classical.choose_spec ((multiples A n).mkQ_surjective q)
  let e : (A ⧸ multiples A n) ↪ A :=
    ⟨f, fun q r hr => by simpa only [hf] using congrArg (multiples A n).mkQ hr⟩
  let R : Finset A := Finset.univ.map e
  refine ⟨R, ?_, by simp [R, Nat.card_eq_fintype_card]⟩
  intro P
  let q := (multiples A n).mkQ P
  have he : Submodule.Quotient.mk P = (Submodule.Quotient.mk (e q) : A ⧸ multiples A n) :=
    (hf q).symm
  obtain ⟨S, hS⟩ := (mem_multiples A).mp ((Submodule.Quotient.eq _).mp he)
  exact ⟨e q, Finset.mem_map.mpr ⟨q, Finset.mem_univ _, rfl⟩, S, by
    rw [hS]; abel⟩

/-- Two finite covers combine, with no more than the product of their sizes. -/
theorem cover_mul {m n : ℕ} (h : m.Coprime n) {R S : Finset A}
    (hR : IsCover A m R) (hS : IsCover A n S) :
    ∃ T : Finset A, IsCover A (m*n) T ∧ T.card ≤ R.card * S.card := by
  let : Finite (A ⧸ multiples A m) := Finite.of_surjective _ (representatives_surjective A hR)
  let : Finite (A ⧸ multiples A n) := Finite.of_surjective _ (representatives_surjective A hS)
  let : Finite (A ⧸ multiples A (m*n)) :=
    Finite.of_injective (quotientMulEquiv A h) (quotientMulEquiv A h).injective
  obtain ⟨T, hT, hcard⟩ := exists_exact_cover A (m*n)
  exact ⟨T, hT, by rw [hcard, quotient_card_mul A h]
                   exact Nat.mul_le_mul (quotient_card_le A hR) (quotient_card_le A hS)⟩

/-- An annihilator gives a single-representative cover at the next modulus. -/
theorem cover_succ_of_annihilator (m r : ℕ) (hm : 0 < m)
    (hA : ∀ P : A, m • P = 0) :
    2 ≤ m+1 ∧ ∃ R : Finset A, IsCover A (m+1) R ∧ R.card < (m+1)^(r+2) := by
  classical
  refine ⟨by omega, {0}, ?_, ?_⟩
  · intro P
    exact ⟨0, by simp, P, by simp [add_nsmul, hA]⟩
  · simpa using (one_lt_pow₀ (show 1 < m+1 by omega) (show r+2 ≠ 0 by omega))


/-- The strict size test in the assignment, at a fixed multiplication modulus. -/
def GoodSize (n r : ℕ) : Prop :=
  ∃ R : Finset A, IsCover A n R ∧ R.card < n^(r+2)

private theorem covers_factors {m n : ℕ} {R : Finset A} (h : IsCover A (m*n) R) :
    IsCover A m R ∧ IsCover A n R := by
  constructor
  · intro P
    obtain ⟨Q, hQ, S, hS⟩ := h P
    refine ⟨Q, hQ, n • S, ?_⟩
    rw [← mul_nsmul']
    exact hS
  · intro P
    obtain ⟨Q, hQ, S, hS⟩ := h P
    refine ⟨Q, hQ, m • S, ?_⟩
    rw [← mul_nsmul', Nat.mul_comm n m]
    exact hS

/-- A successful coprime product modulus has at least one successful factor. -/
theorem goodSize_factor {m n r : ℕ} (h : m.Coprime n) (hg : GoodSize A (m*n) r) :
    GoodSize A m r ∨ GoodSize A n r := by
  obtain ⟨R, hR, hsmall⟩ := hg
  obtain ⟨hm, hn⟩ := covers_factors A hR
  let : Finite (A ⧸ multiples A m) := Finite.of_surjective _ (representatives_surjective A hm)
  let : Finite (A ⧸ multiples A n) := Finite.of_surjective _ (representatives_surjective A hn)
  have hprod := (quotient_card_le A hR).trans_lt hsmall
  rw [quotient_card_mul A h, mul_pow] at hprod
  have hsplit : Nat.card (A ⧸ multiples A m) < m^(r+2) ∨
      Nat.card (A ⧸ multiples A n) < n^(r+2) := by
    by_contra! hfail
    exact (not_le_of_gt hprod) (Nat.mul_le_mul hfail.1 hfail.2)
  rcases hsplit with hleft | hright
  · obtain ⟨S, hS, hcard⟩ := exists_exact_cover A m
    exact Or.inl ⟨S, hS, by simpa only [hcard] using hleft⟩
  · obtain ⟨S, hS, hcard⟩ := exists_exact_cover A n
    exact Or.inr ⟨S, hS, by simpa only [hcard] using hright⟩

/-- A certificate at any modulus at least two yields one at a prime power dividing it. -/
theorem goodSize_prime_power (n r : ℕ) (hn : 2 ≤ n) (hg : GoodSize A n r) :
    ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ p^k ∣ n ∧ GoodSize A (p^k) r := by
  refine (Nat.recOnPosPrimePosCoprime
    (motive := fun t => 2 ≤ t → GoodSize A t r →
      ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ p^k ∣ t ∧ GoodSize A (p^k) r)
    ?_ (by omega) (by omega) ?_ n) hn hg
  · intro p k hp hk _ hkGood
    exact ⟨p, k, hp, hk, dvd_rfl, hkGood⟩
  · intro a b ha hb hab iha ihb _ habGood
    rcases goodSize_factor A hab habGood with haGood | hbGood
    · obtain ⟨p, k, hp, hk, hd, hg⟩ := iha ha haGood
      exact ⟨p, k, hp, hk, hd.trans (dvd_mul_right a b), hg⟩
    · obtain ⟨p, k, hp, hk, hd, hg⟩ := ihb hb hbGood
      exact ⟨p, k, hp, hk, hd.trans (dvd_mul_left b a), hg⟩

/-- Existence in the original finite-cover target is equivalent to existence at a prime power. -/
theorem exists_goodSize_iff_prime_power (r : ℕ) :
    (∃ n : ℕ, 2 ≤ n ∧ GoodSize A n r) ↔
      ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ GoodSize A (p^k) r := by
  constructor
  · rintro ⟨n, hn, hg⟩
    obtain ⟨p,k,hp,hk,_, hcert⟩ := goodSize_prime_power A n r hn hg
    exact ⟨p,k,hp,hk,hcert⟩
  · rintro ⟨p,k,hp,hk,hcert⟩
    have hgt : 1 < p^k := one_lt_pow₀ hp.one_lt hk.ne'
    exact ⟨p^k,hgt,hcert⟩

#print axioms quotientMulEquiv
#print axioms quotient_card_mul
#print axioms cover_mul
#print axioms cover_succ_of_annihilator
#print axioms goodSize_factor
#print axioms goodSize_prime_power
#print axioms exists_goodSize_iff_prime_power

end BSDCoverCRT
