"""Regenerate #check and #print axioms commands for public TR05 theorems."""
from pathlib import Path
import re

root = Path(__file__).resolve().parent.parent
audit = root / 'Audit.lean'
marker = '-- Public proof obligations and transitive axioms'
names = []
for module in sorted((root/'lean'/'TR05').glob('*.lean')):
    namespaces = []
    for line in module.read_text().splitlines():
        line = line.strip()
        if line.startswith('namespace '):
            namespaces.append(line.split()[1])
        if line.startswith('end ') and namespaces and line.split()[1] == namespaces[-1]:
            namespaces.pop()
        if found := re.match(r'(?:@\[simp\] )?(?:theorem|lemma) ([^ (\{:]+)', line):
            names.append('.'.join(namespaces+[found[1]]))

base = audit.read_text().split(marker)[0].rstrip() + '\n\n' + marker + '\n'
for name in names:
    base += f'#check @{name}\n#print axioms {name}\n'
audit.write_text(base)
print('Public theorem count', len(names))
