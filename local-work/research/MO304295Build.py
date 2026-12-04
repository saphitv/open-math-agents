from pathlib import Path
import sys
d=Path('.oma/work')
parts=sys.argv[1:] or ['Defs','Slopes','Tree','Pack','Inject','Tiles','Pad','Upper','Conclusion','Growth','Log','Chunks','UniformUpper','Uniform','Exact']
s='import Mathlib\n\n/-!\n# Counting partitions into long arithmetic progressions\n\nThe interval is numbered from zero. Translating by one gives the usual set from one to n.\nSource: https://mathoverflow.net/questions/304295\n-/\nnamespace APPacking\nopen Finset\n\n'+'\n'.join((d/f'MO304295{p}.part').read_text() for p in parts)
targets=['packing_lower','partitions_lower','partitions_upper','growth_window','log_growth','chunk_lower','partitions_uniform_upper','variable_length_bounds','covers_rec','ap_recurrence'] if not sys.argv[1:] else []
s+='\n'+'\n'.join('#print axioms '+n for n in targets if ('theorem '+n+' ') in s)+'\nend APPacking\n'
(d/('MO304295Trial.lean' if sys.argv[1:] else 'MO304295Checked.lean')).write_text(s)
