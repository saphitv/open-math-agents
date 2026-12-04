import FormalConjecturesForMathlib.Combinatorics.Digraph.Tournament
import Mathlib

namespace TournamentBlowup
open scoped Classical

def expand {W : Type} (G : Digraph W) (k : ℕ) : Digraph (W × Fin k) :=
  ⟨fun u v => G.Adj u.1 v.1 ∨ (u.1 = v.1 ∧ u.2 < v.2)⟩

lemma tournament {W : Type} {G : Digraph W} (h : G.IsTournament) (k : ℕ) :
    (expand G k).IsTournament := by
  constructor
  · rintro ⟨x,i⟩
    simp [expand, h.1]
  · rintro ⟨x,i⟩ ⟨y,j⟩ hne
    by_cases he : x = y
    · subst y
      have hij : i ≠ j := fun e => hne (by rw [e])
      simpa [expand, h.1] using (show i < j ↔ ¬ j < i from by omega)
    · simpa [expand, he, Ne.symm he] using h.2 x y he

lemma count_lifts {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (D : Digraph V) (G : Digraph W) [DecidableRel D.Adj] [DecidableRel G.Adj] (k : ℕ) :
    D.homCount G * k ^ Fintype.card V ≤ D.homCount (expand G k) := by
  classical
  let liftMap (u : (D →g G) × (V → Fin k)) : D →g expand G k :=
    ⟨fun v => (u.1 v, u.2 v), fun h => Or.inl (u.1.map_adj' h)⟩
  have hinj : Function.Injective liftMap := by
    rintro ⟨f,a⟩ ⟨g,b⟩ he
    have eqv (v : V) := congrArg (fun h : D →g expand G k => h v) he
    have eqf : f.toFun = g.toFun := funext (fun v => congrArg Prod.fst (eqv v))
    have eqa : a = b := funext (fun v => congrArg Prod.snd (eqv v))
    exact Prod.ext (by cases f; cases g; congr) eqa
  simpa [Digraph.homCount, Fintype.card_prod, Fintype.card_fun] using Fintype.card_le_of_injective _ hinj

lemma exact_of_asymptotic {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (c : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ {U : Type} [Fintype U] [DecidableEq U]
      [Nonempty U] (H : Digraph U) [DecidableRel H.Adj], H.IsTournament →
      N ≤ Fintype.card U → D.homDensity H ≤ c + ε)
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W)
    [DecidableRel G.Adj] (hg : G.IsTournament) : D.homDensity G ≤ c := by
  classical
  by_contra! hbad
  obtain ⟨N, hN⟩ := h ((D.homDensity G - c) / 2) (by linarith)
  let k := N + 1
  have hk : 0 < k := Nat.succ_pos _
  letI : NeZero k := ⟨hk.ne'⟩
  have hcard : N ≤ Fintype.card (W × Fin k) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    have := Nat.le_mul_of_pos_left k (Fintype.card_pos (α := W))
    omega
  have hb := hN (expand G k) (tournament hg k) hcard
  have lifts := count_lifts D G k
  have hmono : D.homDensity G ≤ D.homDensity (expand G k) := by
    unfold Digraph.homDensity
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_pow]
    have hw : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
    have hkr : (0 : ℝ) < k := by exact_mod_cast hk
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hreal : (D.homCount G : ℝ) * (k : ℝ) ^ Fintype.card V ≤
        D.homCount (expand G k) := by exact_mod_cast lifts
    nlinarith only [mul_le_mul_of_nonneg_right hreal (pow_nonneg hw.le (Fintype.card V))]
  linarith
end TournamentBlowup

#print axioms TournamentBlowup.exact_of_asymptotic
