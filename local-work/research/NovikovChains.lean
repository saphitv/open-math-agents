import Mathlib

/-! Singular cochains, pullback, and the integral local criterion for a fundamental cycle. -/
noncomputable section
namespace NovikovChains

abbrev Simplex (X : Type*) [TopologicalSpace X] (d : ℕ) :=
  C(stdSimplex ℝ (Fin (d+1)), X)
abbrev Chain (X : Type*) [TopologicalSpace X] (d : ℕ) := Simplex X d →₀ ℤ
abbrev Cochain (X : Type*) [TopologicalSpace X] (d : ℕ) := Simplex X d → ℚ

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def restrict {n m : ℕ} (v : Fin (n+1) → Fin (m+1)) (s : Simplex X m) : Simplex X n :=
  s.comp ⟨stdSimplex.map v, stdSimplex.continuous_map v⟩

def boundary {n : ℕ} : Chain X (n+1) →ₗ[ℤ] Chain X n :=
  Finsupp.linearCombination ℤ (fun s => ∑ i : Fin (n+2),
    Finsupp.single (restrict i.succAbove s) ((-1 : ℤ)^i.val))

/-- A relative chain is zero at x when all simplices with nonzero coefficient avoid x. -/
def Away {n : ℕ} (x : X) (c : Chain X n) : Prop :=
  ∀ s, c s ≠ 0 → x ∉ Set.range s

def IsCycle : {n : ℕ} → Chain X n → Prop
  | 0, _ => True
  | _+1, c => boundary c = 0

def LocalCycle (x : X) : {n : ℕ} → Chain X n → Prop
  | 0, _ => True
  | _+1, c => Away x (boundary c)

/-- The cycle maps to an integral generator at every point:
    every local cycle is homologous to a unique integer multiple of it. -/
def IsFundamental {n : ℕ} (c : Chain X n) : Prop :=
  IsCycle c ∧ ∀ (x : X) (a : Chain X n), LocalCycle x a →
    ∃! k : ℤ, ∃ w : Chain X (n+1), Away x (a - k • c - boundary w)

def cup {p q : ℕ} (a : Cochain X p) (b : Cochain X q) : Cochain X (p+q) :=
  fun s => a (restrict (fun i => ⟨i.val, by have := i.isLt; omega⟩) s) *
    b (restrict (fun i => ⟨p+i.val, by have := i.isLt; omega⟩) s)

def pull (f : C(X,Y)) {p : ℕ} (a : Cochain Y p) : Cochain X p :=
  fun s => a (f.comp s)

theorem pull_cup (f : C(X,Y)) {p q : ℕ} (a : Cochain Y p) (b : Cochain Y q) :
    pull f (cup a b) = cup (pull f a) (pull f b) := rfl

def pair {d : ℕ} (a : Cochain X d) : Chain X d →ₗ[ℤ] ℚ :=
  Finsupp.linearCombination ℤ a

def push (f : C(X,Y)) {d : ℕ} : Chain X d →ₗ[ℤ] Chain Y d :=
  Finsupp.linearCombination ℤ (fun s => Finsupp.single (f.comp s) (1 : ℤ))

theorem pair_pull (f : C(X,Y)) {d : ℕ} (a : Cochain Y d) (z : Chain X d) :
    pair (pull f a) z = pair a (push f z) := by
  have h : pair (pull f a) = (pair a).comp (push f) := by
    ext s
    simp [pull, pair, push, Finsupp.linearCombination_single]
  exact DFunLike.congr_fun h z

#print axioms pair_pull
#print axioms pull_cup
end NovikovChains
