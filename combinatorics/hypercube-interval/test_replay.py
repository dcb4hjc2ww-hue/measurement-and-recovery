"""Negative controls. Run after creating gray.csv and compiling replay."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

with Path("gray.csv").open() as f:
    original = f.readlines()
i = next(j for j, s in enumerate(original) if s.startswith("4,4,"))
assert original[i] == "4,4,a167\n"
with TemporaryDirectory() as directory:
    p = Path(directory) / "test.csv"
    for meaning, lines in (
        ("a correct start labeled with the wrong time", original[:i]+["4,4,3333\n"]+original[i+1:]),
        ("one blue vertex missing", original[:i]+["4,4,a166\n"]+original[i+1:]),
        ("a duplicated row", original[:i]+original[i-1:]),
        ("a missing dimension", original[:i+1]),
    ):
        p.write_text("".join(lines))
        proc = run(["./replay", str(p)], capture_output=True, text=True)
        if proc.returncode != 1 or not proc.stderr.startswith("Replay rejected:"):
            raise RuntimeError((meaning, proc.returncode, proc.stderr))
        print("Rejected",meaning)
