"""Reformat fixed inputs for the independent orbit-inclusion test in Merge.cpp."""
from pathlib import Path
import csv, json
assert __debug__
out=Path("private")
out.mkdir(exist_ok=True)
def store(path, pairs):
    with open(out/path,'w') as f:
        f.write("parent,type,canonical,stabilizer\n")
        for hx,s in pairs:
            assert len(hx)==112 and int(hx,16).bit_count()==304 and 645120%s==0
            f.write(f"-1,-1,{hx},{s}\n")
public=list(csv.DictReader(open("reference/reps.csv")))
assert len(public)==180
sizes=[int(r["reported_orbit_size"]) for r in public]
assert all(645120%s==0 for s in sizes) and sum(sizes)==34227200
store('core.csv',[(r['edges'],645120//s) for r,s in zip(public,sizes)])
store('one.csv',[(json.load(open("witness.json"))["witness_msb"],36)])
print("Prepared 180 reference rows and the counterexample for Merge.")
