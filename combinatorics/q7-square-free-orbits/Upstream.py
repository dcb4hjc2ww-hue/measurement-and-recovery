"""Check the reference CSV against two unmodified upstream JSON files."""
import csv, json
from pathlib import Path
from hashlib import sha256
from Antipodes import DIGEST
assert __debug__
def source(name,digest):
    b = (Path("private")/name).read_bytes()
    assert sha256(b).hexdigest()==digest
    return json.loads(b)
w=source("q7_orbit_witnesses.json","4e5d7667664b48291ea9d132ac1a07d7e2d3a92d140323d426508b31425ef8b7")
c=source("q7_orbit_census.json","6f75462c283d66c671681c5fe72a16c7e4c85c753d14b94710d8c7a947f83480")
assert w["catalogue_sha256"]==DIGEST
assert len(c["orbit_lengths"])==len(w["canonical"])==180
rows=list(csv.reader(open("reference/reps.csv")))[1:]
assert rows==[[str(i),hx,str(size)] for i,(hx,size) in enumerate(zip(w["canonical"],c["orbit_lengths"]))]
print("All 180 reference codes, indices and orbit lengths match the two archived inputs.")
print("Upstream labelled count",sum(c["orbit_lengths"]))
