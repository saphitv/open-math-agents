from pathlib import Path

work = Path(".oma/work")
sources = ["TwoAdic", "Odd", "Field"]
body = []
for name in sources:
    source = (work / f"ParallelCubes{name}.lean").read_text()
    content = source.split("namespace OMA.A262880Local", 1)[1].rsplit("end OMA.A262880Local", 1)[0]
    body.append(content.strip())

header = """import Mathlib

/-! Prime-power solubility for the completed-square form of OEIS A262880 (i). -/
namespace OMA.A262880Local
"""
integration = """/-- The unused third cube may be zero for every prime-power modulus. -/
theorem prime_power_local (p b c n k : ℕ) (hp : p.Prime)
    (hb : 1 ≤ b) (hb' : b ≤ 4) :
    ∃ u x y z : ℕ, Nat.Coprime u p ∧
      Nat.ModEq (p^k) (u^2+8*(x^3+b*y^3+c*z^3)) (8*n+1) := by
  by_cases hp2 : p = 2
  · subst p
    exact two_adic_local n b c k
  · obtain ⟨u,x,y,hu,h⟩ := odd_prime_seed p b n hp hp2 hb hb'
    obtain ⟨v,hv,he⟩ := odd_prime_square_lift p u (8*(x^3+b*y^3)) (8*n+1) hp hp2 hu h k
    exact ⟨v,x,y,0,hv,by simpa using he⟩

#print axioms prime_power_local
end OMA.A262880Local
"""
(work / "ParallelCubesLocal.lean").write_text(header + "\n" + "\n\n".join(body) + "\n\n" + integration)
