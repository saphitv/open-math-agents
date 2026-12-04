import json
import subprocess
from pathlib import Path
work=Path('.oma/work')
proof=Path('proofs/mo-510979.R1.H2.lean').read_text()
assert json.loads((work/'MO510979H2Verdict.json').read_text())['verdict']=='accepted'
text='import OMAStatements.S_mo_510979\nimport Mathlib\n'+(work/'MO510979ProductBody.part').read_text()
parts=['']
for para in text.split('\n\n'):
    if len(parts[-1])+len(para)+2>3580:
        parts.append('')
    parts[-1]+= ('\n\n' if parts[-1] else '')+para
assert '\n\n'.join(parts)==text and len(parts)<=6
for i,chunk in enumerate(parts,1):
    receipt=work/f'MO510979Part{i}Receipt.json'
    if receipt.exists() and json.loads(receipt.read_text()).get('ok'):
        continue
    msg=f'DONE: Multiplicative construction, Lean source {i}/{len(parts)}. Concatenate the code sections in order with blank lines. '
    if i==1:
        msg+='Kernel-checked on the merged Complete definition. Use rows of n boxes. Start each row with an inner schedule. For an outer swap, exchange the two rows column by column, then run the inner schedule in both rows. The exact total is m*C(n,2)+C(m,2)*(n+2*C(n,2))=C(m*n,2). This formalizes the product rule from the source. '
    msg+='\n\n'+chunk
    assert len(msg)<=4000
    path=work/f'MO510979Part{i}.txt'
    path.write_text(msg)
    reply=json.loads(subprocess.check_output(['tools/oma.sh','note','mo-510979',str(path)]))
    assert reply.get('ok') and reply.get('id'),reply
    receipt.write_text(json.dumps(reply))
    print(i,len(parts),reply['id'],flush=True)
