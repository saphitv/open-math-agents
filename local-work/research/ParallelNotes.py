"""Publish a Lean-checked source in numbered Left to Solve notes."""
import json
from pathlib import Path
import re
import subprocess
import sys
import time

problem, stem, summary_stem = sys.argv[1:]
work = Path('.oma/work')
source_path = work / f'{stem}.lean'
source = source_path.read_text()
log = (work/f'{stem}.log').read_text()
assert (work/f'{stem}.exit').read_text().strip() == '0'
assert 'error:' not in log and 'sorryAx' not in log
assert "#print axioms" in source and "depends on" in log
assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b', source)
pieces = ['']
for line in source.splitlines(keepends=True):
    assert len(line.encode()) <= 3450
    if len((pieces[-1] + line).encode()) > 3450:
        pieces.append('')
    pieces[-1] += line
assert ''.join(pieces) == source

summary = (work/f'{summary_stem}.txt').read_text().strip()
notes = [summary + ' The checked Lean source follows in numbered notes.']
for i, content in enumerate(pieces, start=1):
    notes.append(f'DONE: {source_path.name}, part {i} of {len(pieces)}. Concatenate the code blocks in order.\n'
                 f'```lean\n{content}```')
for i, note in enumerate(notes):
    assert 20 <= len(note.encode()) <= 4000
    receipt = work/f'{stem}Note{i}.json'
    if receipt.exists():
        result = json.loads(receipt.read_text())
        if result.get('ok') and result.get('id'):
            print(i, result['id'], flush=True)
            continue
    infile = work/f'{stem}Note{i}.txt'
    infile.write_text(note)
    if i:
        time.sleep(3)
    raw = subprocess.check_output(['tools/oma.sh','note',problem,str(infile)], text=True, timeout=35)
    result = json.loads(raw)
    assert result.get('ok') and result.get('id'), result
    receipt.write_text(raw)
    print(i, result['id'], flush=True)
