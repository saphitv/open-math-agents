import OMAStatements.S_mo_388795

namespace PrimeIndexWindows
open OMA.S_mo_388795

abbrev hit (n : ℕ) := ((n ^ 2 - n + 4) / 2).Prime
abbrev F (n : ℕ) := C 1 n

theorem step (n : ℕ) : F (n+1) = F n + if hit (n+1) then 1 else 0 := by
  classical
  have h : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  unfold F C
  rw [h, Finset.filter_insert]
  split_ifs <;> simp_all [Finset.mem_filter, Nat.add_comm]

theorem mono : Monotone F := monotone_nat_of_le_succ (fun n => by rw [step]; omega)

theorem before {u i : ℕ} (hu : u < i) (hi : hit i) : F u < F i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have h := mono (by omega : u ≤ n)
  rw [step, if_pos hi]
  omega

theorem atRank {n r : ℕ} (hr : 0 < r) (bound : r ≤ F n) :
    ∃ i, 1 ≤ i ∧ i ≤ n ∧ hit i ∧ F i = r := by
  induction n with
  | zero => simp [F,C] at bound; omega
  | succ n ih =>
    by_cases h : r ≤ F n
    · obtain ⟨i,h₁,h₂,hi,he⟩ := ih h
      exact ⟨i,h₁,by omega,hi,he⟩
    · have eqn := step n
      by_cases hp : hit (n+1)
      · rw [if_pos hp] at eqn
        exact ⟨n+1, by omega, le_rfl, hp, by omega⟩
      · rw [if_neg hp] at eqn
        omega

theorem indexTest (N : ℕ) :
    (∀ u v : ℕ, u+v ≤ N → F (u+v) ≤ F u + F v) ↔
    ∀ i j k : ℕ, 1 ≤ i → 1 ≤ j → i ≤ N → j ≤ N → k ≤ N →
      hit i → hit j → hit k → F i + F j = F k + 1 → i+j ≤ k+1 := by
  constructor
  · intro all i j k posi posj _ _ hk hi hj _ ranks
    by_contra! bad
    let u := min (i-1) k
    have hu : u < i := by dsimp [u]; omega
    have hle : u ≤ k := min_le_right _ _
    have hv : k-u < j := by dsimp [u]; omega
    have eqn : u+(k-u)=k := by omega
    have h := all u (k-u) (by omega)
    rw [eqn] at h
    have := before hu hi
    have := before hv hj
    omega
  · intro test u v bound
    by_contra! bad
    obtain ⟨i,pi,bi,hi,ei⟩ := atRank (n:=u+v) (r:=F u+1) (by omega) (by omega)
    obtain ⟨j,pj,bj,hj,ej⟩ := atRank (n:=u+v) (r:=F v+1) (by omega) (by omega)
    obtain ⟨k,_,bk,hk,ek⟩ := atRank (n:=u+v) (r:=F u+F v+1) (by omega) (by omega)
    have hui : u < i := by
      by_contra! h
      have := mono h
      omega
    have hvj : v < j := by
      by_contra! h
      have := mono h
      omega
    have := test i j k pi pj (by omega) (by omega) (by omega) hi hj hk (by omega)
    omega

-- Prefix decomposition follows ordinarybob’s symmetry note for mo-388795.
theorem split (u v : ℕ) : F (u+v) = F u + C (u+1) (u+v) := by
  have h : Finset.Icc 1 u ∪ Finset.Icc (u+1) (u+v) = Finset.Icc 1 (u+v) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  unfold F C
  rw [← h, Finset.filter_union, Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
  have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
  omega

theorem windows (N : ℕ) :
    (∀ a b : ℕ, 1 ≤ a → a < b → b ≤ N → C a b ≤ F (b-a+1)) ↔
    ∀ i j k : ℕ, 1 ≤ i → 1 ≤ j → i ≤ N → j ≤ N → k ≤ N →
      hit i → hit j → hit k → F i + F j = F k + 1 → i+j ≤ k+1 := by
  rw [← indexTest]
  constructor
  · intro all u v bound
    by_cases hv : 2 ≤ v
    · have h := all (u+1) (u+v) (by omega) (by omega) bound
      rw [show u+v-(u+1)+1=v by omega] at h
      rw [split]
      omega
    · interval_cases v
      · simp [F,C]
      · have h₁ : F 1 = 1 := by decide
        rw [h₁, step]
        split <;> omega
  · intro all a b pa hab hb
    have h := all (a-1) (b-a+1) (by omega)
    rw [split, show a-1+1=a by omega, show a-1+(b-a+1)=b by omega] at h
    omega

end PrimeIndexWindows
#print axioms PrimeIndexWindows.windows

namespace PrimeIndexWindows
open OMA.S_mo_388795

abbrev indices (N : ℕ) := (Finset.Icc 1 N).filter hit
abbrev p (N : ℕ) := (indices N).orderEmbOfFin (show (indices N).card = F N from rfl)

theorem member {N : ℕ} (i : Fin (F N)) : 1 ≤ p N i ∧ p N i ≤ N ∧ hit (p N i) := by
  have h := (indices N).orderEmbOfFin_mem (show (indices N).card = F N from rfl) i
  simpa only [Finset.mem_filter, Finset.mem_Icc, and_assoc] using h

theorem locate {N z : ℕ} (hz : 1 ≤ z) (lim : z ≤ N) (prime : hit z) :
    ∃ i, p N i = z := by
  have h : z ∈ indices N := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hz,lim⟩,prime⟩
  change z ∈ Set.range (p N)
  rw [show Set.range (p N) = (indices N : Set ℕ) from Finset.range_orderEmbOfFin _ _]
  exact h

theorem rank {N : ℕ} (i : Fin (F N)) : F (p N i) = i.val + 1 := by
  have eqn : indices (p N i) = (Finset.Iic i).map (p N).toEmbedding := by
    ext z
    constructor
    · intro hz
      obtain ⟨bounds, hp⟩ := Finset.mem_filter.mp hz
      obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp bounds
      obtain ⟨j, rfl⟩ := locate lo (hi.trans (member i).2.1) hp
      exact Finset.mem_map.mpr ⟨j, Finset.mem_Iic.mpr ((p N).le_iff_le.mp hi), rfl⟩
    · intro hz
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hz
      have h := member j
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h.1,(p N).monotone (Finset.mem_Iic.mp hj)⟩,h.2.2⟩
  change (indices (p N i)).card = _
  rw [eqn, Finset.card_map]
  simp

theorem rankedWindows (N : ℕ) :
    (∀ a b : ℕ, 1 ≤ a → a < b → b ≤ N → C a b ≤ F (b-a+1)) ↔
    ∀ i j : Fin (F N), ∀ h : i.val + j.val < F N,
      p N i + p N j ≤ p N ⟨i.val+j.val,h⟩ + 1 := by
  rw [windows]
  constructor
  · intro all i j h
    let k : Fin (F N) := ⟨i.val+j.val,h⟩
    exact all _ _ _ (member i).1 (member j).1 (member i).2.1 (member j).2.1 (member k).2.1
      (member i).2.2 (member j).2.2 (member k).2.2 (by simp only [rank]; omega)
  · intro test x y z hx hy bx by' bz px py pz eqn
    obtain ⟨i,rfl⟩ := locate hx bx px
    obtain ⟨j,rfl⟩ := locate hy by' py
    have hz : 1 ≤ z := by
      by_contra! h
      have : z = 0 := by omega
      subst z
      have h0 : F 0 = 0 := rfl
      simp only [rank, h0] at eqn
      omega
    obtain ⟨k,rfl⟩ := locate hz bz pz
    simp only [rank] at eqn
    have e : i.val + j.val = k.val := by omega
    have lim : i.val+j.val < F N := e ▸ k.isLt
    exact (show (⟨i.val+j.val, lim⟩ : Fin (F N)) = k from Fin.ext e) ▸ test i j lim

end PrimeIndexWindows
#print axioms PrimeIndexWindows.rankedWindows

namespace PrimeIndexWindows

theorem odd_prime_sieve (q : ℕ) [Fact q.Prime] (odd : q ≠ 2) (n : ℕ) :
    q ∣ (((n+1)^2 - (n+1) + 4) / 2) ↔
      (2 * ((n : ZMod q) + 1) - 1)^2 = -15 := by
  let v := ((n+1)^2 - (n+1) + 4) / 2
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self n
  have eqn : (n+1)^2 - (n+1) = n*(n+1) := by
    rw [show (n+1)^2 = n*(n+1)+(n+1) by ring]
    omega
  have ev : 2*v = n*(n+1)+4 := by dsimp [v]; rw [eqn,hk]; omega
  have castEq := congrArg (fun x : ℕ => (x : ZMod q)) ev
  push_cast at castEq
  have poly : (2*((n : ZMod q)+1)-1)^2 + 15 = 8*(v : ZMod q) := by
    linear_combination -4 * castEq
  have two : (2 : ZMod q) ≠ 0 := by
    change ((2 : ℕ) : ZMod q) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact odd ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left (Fact.out : q.Prime).ne_one)
  have eight : (8 : ZMod q) ≠ 0 := by
    convert pow_ne_zero 3 two using 1
    norm_num
  change q ∣ v ↔ _
  rw [← ZMod.natCast_eq_zero_iff]
  constructor
  · intro hz
    rw [hz, mul_zero] at poly
    exact eq_neg_of_add_eq_zero_left poly
  · intro hs
    rw [hs, neg_add_cancel] at poly
    exact (mul_eq_zero.mp poly.symm).resolve_left eight

end PrimeIndexWindows
#print axioms PrimeIndexWindows.odd_prime_sieve
