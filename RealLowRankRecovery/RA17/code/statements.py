"""Write the inspection driver, using the names printed by the library."""
from pathlib import Path
import re
s = Path('logs/build.log').read_text()
targets = sorted(set(re.findall(r"'(RA17\.[^']+)' (?:depends on axioms|does not depend on any axioms)", s)))
if 'RA17.classification' not in targets:
    raise ValueError("Incomplete build log")
with Path('Statements.lean').open('w') as f:
    print('import RA17\n', file=f)
    for symbol in ['Uniform','measure','mu','HighRank','M','Graph.answer','Graph.integer','Graph.targets',
                   'Graph.common','Graph.order','Graph.edge','Sieve.value','count','test','rowOK','energy']:
        print('#print RA17.'+symbol,file=f)
    for name in targets:
        print('#check '+name+'\n#print axioms '+name,file=f)
print(len(targets), "inspected declarations")
