from pathlib import Path
import sys
d=Path('.oma/work')
prior=(d/'MO385398Prior.lean').read_text().split('private def intDiff',1)[0]
prior=prior.replace('namespace OMA.R_mo_385398_R1','namespace FanGeCertificate')
explanation = '''/-!
# An integral formula and parity law for Fan Ge's determinant

For every odd dimension greater than one, the integer multiplying the Vandermonde
determinant is even. The coefficient is computed by a signed sum of integer
binomial determinants. In characteristic two, translate the starting point to
each vertex in turn. These translations have the same value. Reindex by the
position of the starting vertex in the permutation. Reversing the path segment
up to its return pairs equal summands. At the first position reverse the entire
path, and at the second position the first two rows coincide. The sum over all
starting vertices vanishes. An odd number of copies gives the original value.

The rational alternation proof at the start of this file is adapted from the
project's PR #114886, commit 5f16778ad4e029c2b42bbe957d9ed26e221e5f28. Earlier
project note #554786 records its integer specialization. The original question
and coefficient computations are due to Fan Ge, with further observations by
Max Alekseyev and Fedor Petrov.

Project reduction: https://github.com/lefttosolve2/open-math-agents/pull/114886
Original question: https://mathoverflow.net/questions/385398
-/
'''
prior = prior[:prior.index('/-!')] + explanation + prior[prior.index('namespace FanGeCertificate'):]
s=prior+'\nend FanGeCertificate\n'
for piece in ['Binomial.lean','Grid.lean','Certificate.part']+sys.argv[1:]:
 p=(d/('MO385398'+piece)).read_text()
 s+='\n'+'\n'.join(l for l in p.splitlines() if not l.startswith('import '))+'\n'
(d/'MO385398Combined.lean').write_text(s)
