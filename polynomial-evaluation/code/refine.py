"""Refine search output with integer Newton corrections and create the certificate."""
from verify import D,CASES,CERT,data,preconditioner,dot
from pathlib import Path
import sys
import json

def refine(record):
    j,s,a,v=record
    z=[round(x*D) for x in v]
    for _ in range(8):
        r,J,d=data(j,s,a,z)
        delta=[(dot(row,r)+d//2)//d for row in preconditioner(J,d)]
        z=[x-y for x,y in zip(z,delta)]
        if max(map(abs,delta))<=1:
            break
    return [j,s,a,z]

if __name__=='__main__':
    if len(sys.argv)>1:
        src=Path(sys.argv[1])
        seeds=[json.loads((src/f"{j}_{s}.json").read_text()) for j,s in CASES]
    else:
        seeds=json.loads(CERT.with_name("seeds.json").read_text())
    if [(j,s) for j,s,_,_ in seeds] != CASES:
        raise ValueError("seed cases")
    anchors=[refine(record) for record in seeds]
    CERT.write_text(json.dumps(anchors,indent=1)+"\n")
