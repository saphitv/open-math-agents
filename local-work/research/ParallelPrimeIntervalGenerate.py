from math import isqrt
from pathlib import Path
import sys

work = Path(".oma/work")
bound = int(sys.argv[1]) if len(sys.argv) > 1 else 100_000
sieve = bytearray(b"\1") * (bound + isqrt(bound) + 3)
sieve[:2] = b"\0\0"
for p in range(2, isqrt(len(sieve) - 1) + 1):
    if sieve[p]:
        sieve[p*p::p] = b"\0" * ((len(sieve)-1-p*p)//p+1)

a = 117
chain = [a]
while a <= bound:
    p = next((p for p in range(a+isqrt(a), a, -1) if sieve[p]), None)
    if p is None:
        raise ValueError(f"No prime witness at {a}")
    chain.append(p)
    a = p

block_size = 46
blocks = [(chain[i], chain[i+1:i+block_size+1])
          for i in range(0, len(chain)-1, block_size)]
out = ["import OMAReductions.R_oeis_a127441_R1",
       "import Mathlib.Tactic.NormNum.Prime",
       "",
       (work/"ParallelPrimeIntervalCore.part").read_text()]
for i, (start, values) in enumerate(blocks):
    out += [f"private def block{i} : List ℕ :="]
    rows = [", ".join(map(str, values[j:j+10])) for j in range(0, len(values), 10)]
    out += ["  [" + ",\n   ".join(rows) + "]", "",
            "set_option maxRecDepth 4096 in",
            "set_option maxHeartbeats 3000000 in",
            f"private theorem block{i}_ok : ChainOK {start} block{i} := by",
            f"  norm_num [block{i}, ChainOK]", ""]
out += ["set_option maxRecDepth 4096 in",
        "set_option maxHeartbeats 3000000 in",
        f"/-- The prime interval claim holds for every integer from 117 through {bound}. -/",
        f"theorem verified_through_{bound} (n : ℕ) (hn : 116 < n) (hb : n ≤ {bound}) :",
        "    ∃ p : ℕ, p.Prime ∧ n < p ∧ (p-n)^2 ≤ n := by"]
for i, (start, values) in enumerate(blocks):
    end = values[-1]
    if i + 1 < len(blocks):
        out += [f"  by_cases h{i} : n < {end}",
                f"  · apply chain_covers block{i} {start} n block{i}_ok (by omega)",
                f"    change n < {end}",
                f"    exact h{i}"]
    else:
        out += [f"  apply chain_covers block{i} {start} n block{i}_ok (by omega)",
                f"  change n < {end}",
                "  omega"]
out += ["", "end OMA.A127441", "",
        "#print axioms OMA.A127441.iff_prime_starts",
        f"#print axioms OMA.A127441.verified_through_{bound}"]
print(f"{len(chain)-1} checked links in {len(blocks)} blocks through {bound}; last prime {chain[-1]}")
(work/f"ParallelPrimeInterval{bound}.lean").write_text("\n".join(out)+"\n")
