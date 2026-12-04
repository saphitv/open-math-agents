"""Generate Lean trajectory and primality certificates using GNU factor as an untrusted oracle."""
from functools import cache
from pathlib import Path
from subprocess import check_output
import sys

@cache
def fac(n):
    return tuple(map(int,check_output(["factor",str(n)],text=True).split(":")[1].split()))

def color(n):
    return len(set(fac(n)))

out = []
emit = out.append
def prlist(fs):
    return "[" + ",".join(f"⟨{p},p{p}⟩" for p in fs) + "]"

@cache
def prime(p):
    if p < 1000:
        emit(f"private theorem p{p} : Nat.Prime {p} := by decide")
        return
    fs = fac(p-1)
    for q in set(fs): prime(q)
    a = 2
    while pow(a,p-1,p)!=1 or any(pow(a,(p-1)//q,p)==1 for q in set(fs)):
        a += 1
    emit(f"private theorem p{p} : Nat.Prime {p} := certifyPrime {p} {a} {prlist(fs)} (by decide) rfl (by decide +kernel) (by decide +kernel)")

@cache
def certify(n):
    fs=fac(n)
    for p in set(fs): prime(p)
    emit(f"private theorem c{n} : omega {n} = {color(n)} := certifyColor {prlist(fs)} rfl (by decide)")

@cache
def move(n):
    k=color(n)
    t=n+1
    while color(t)!=k: t+=1
    for a in range(n,t+1): certify(a)
    cert=f"(hit c{t})"
    for a in reversed(range(n+1,t)):
        cert=f"(skip c{a} (by decide) {cert})"
    emit(f"private theorem m{n} : step {n} = {n+t} := move c{n} {cert}")
    return n+t

def path(n,cap):
    v=n
    xs=[]
    while len(xs)<cap and color(v)>=2:
        xs.append(v)
        v=move(v)
    certify(v)
    rest=f"(zero {v})"
    for x in reversed(xs):
        rest=f"(more c{x} (by decide) m{x} {rest})"
    emit(f"theorem run{n} : Run {n} {len(xs)} {v} := {rest}")
    if n==70:
        emit(f"theorem endpoint70 : omega {v} = {color(v)} := c{v}")
        emit("#print axioms run70")
    else:
        assert color(v)<2 and len(xs)<=24
        emit(f"private theorem stop{n} : StopsEarly {n} := ⟨{len(xs)},by decide, by rw [run{n}.2,c{v}]; decide⟩")

d=Path(__file__).parent
cap=int(sys.argv[1]) if len(sys.argv)>1 else 100
emit((d/"CompositeGameCertificate.lean").read_text())
emit("namespace CompositeGameCertificate.Examples\nopen OMA.S_mo_268929\nset_option maxRecDepth 8192\nset_option maxHeartbeats 4000000")
emit("def StopsEarly (n : ℕ) : Prop := ∃ i ≤ 24, omega (step^[i] n) < 2")
for n in range(2,71): path(n,cap if n==70 else 25)
emit("theorem smaller_stop (n : ℕ) (lo : 2 ≤ n) (hi : n < 70) : StopsEarly n := by")
emit("  interval_cases n <;> first" + "".join(f"\n    | exact stop{n}" for n in range(2,70)))
emit("#print axioms smaller_stop\nend CompositeGameCertificate.Examples")
(d/"CompositeGameRuns.lean").write_text("\n".join(out)+"\n")
