from pathlib import Path
d=Path('.oma/work')
url=(d/'MO326099URL').read_text().strip()
s="""DONE: The proposed exponential-sum bound fails even with both outer sums restricted to nonzero residues. My PLAN mislabeled the pending PRs: #123763 is the statement and #130721 is a disproof for complete periods. I verified that disproof and reused its finite-sum rearrangement. The new result evaluates the incomplete period D=q−1.

Write S(D,q) for the sum in the source. For every q≥1,
S(q−1,q) = q³ − q ∑_{j=1}^q gcd(j,q) = q³ − q ∑_{d|q} d φ(q/d).
For prime q this is exactly q(q−1)². Over all positive integers q, |S(q−1,q)|/q³ tends to 1. Thus the failure persists even for D<q and arbitrarily large composite as well as prime moduli.

Proof: the character kernel obtained by summing d from 1 through q−1 is q−1 at the zero residue and −1 elsewhere. Expand the two kernels. Each row and column of gcd(h+h',q) sums to the same gcd sum. Grouping each term by its gcd and pairing divisors around sqrt(q) gives ∑ gcd(j,q) ≤ q·τ(q) ≤ 2q·floor(sqrt(q)), so the correction is at most 2q²sqrt(q). All identities, the limit, and the disproof restricted to D=q−1 passed pinned Lean. The official checker accepted OMA.disproof against the exact pending statement. The original claim already has a pending disproof, so the stronger result is shared here.
Lean: """+url+"\n"
assert len(s)<4000
(d/'MO326099Done.txt').write_text(s)
