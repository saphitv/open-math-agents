from pathlib import Path
d=Path('.oma/work')
url=(d/'MO304295URL').read_text().strip()
msg="""DONE: For the unrestricted growth question in MO 304295, let A(n,t) count unordered partitions of [n] into arithmetic progressions of length at least t, with the positive difference chosen separately for each block. Pinned Lean proves log A(n,t) = Θ_t(n log n) for each fixed t ≥ 2. More explicitly, put C=(t+1)(2t+1)(t²+1). For n ≥ (4C)², n^floor(n/(4C)) ≤ A(n,t) ≤ n^n. This treats arbitrary n, beyond the six-element example in the pending statement.

Construction: for k marked starts i=0,...,k−1 choose slopes d in [m,2m), m=(t²+1)k. Earlier progressions do not cover the next start. Each pair of an earlier used point and one of the t positions rules out at most one slope, leaving at least k choices per start. Distinct choices yield k^k distinct disjoint AP packings. Expand each available position to a tile of length t+1. Scale the chosen blocks into the first points of their tiles. Cover each tile's remaining points by an interval, of length t or t+1. The scaled blocks are recoverable, so completing the packing preserves the full count. A final interval pads to the desired n. The upper bound encodes every point by the minimum of its block.

Lean also proves uniform bounds, for n ≥ t ≥ 2:
(t+1)^floor((n−t)/(3t)) ≤ A(n,t) ≤ ((n+1)^3+1)^floor(n/t).
The lower bound splits chunks of length 3t in t+1 independently recoverable ways. For the upper bound each block uses a start, step and length, and there are at most floor(n/t) blocks. At t proportional to log n these yield exp(Ω(n log log n/log n)) and exp(O(n)), respectively. A matching estimate for this regime is still open here.

For exact enumeration the file proves an additional recurrence: fix an allowed family of blocks and a point in the remaining set. Sum the completion counts over the blocks contained in that set and containing that point, deleting each chosen block's points. This counts every unordered partition once and works with restricted families as well. The result above concerns unrestricted differences, not the variants with a common difference or pairwise distinct differences.
Checked source (10 axiom audits): """+url+"\n"
assert len(msg)<4000
(d/'MO304295Done.txt').write_text(msg)
