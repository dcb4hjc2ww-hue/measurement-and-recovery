"""Check the disjoint exchanges in the same CSV consumed by replay.cpp."""
import csv

def check(file):
    count = 0
    with open(file, newline="") as f:
        rows = csv.reader(f)
        if next(rows) != ["d", "rounds", "blue_hex"]:
            raise ValueError("unexpected CSV header")
        for d in range(2, 15):
            seen = 0
            for t in range(1, 2**(d-2)+1):
                dim, target, mask = next(rows)
                if (int(dim),int(target)) != (d,t):
                    raise ValueError("unexpected dimension or time")
                b = int(mask,16)
                if t == 1:
                    first = b
                else:
                    changed = before ^ b
                    if (before & changed).bit_count()!=1 or (b & changed).bit_count()!=1:
                        raise ValueError("not a single exchange")
                    if seen & changed:
                        raise ValueError("some vertex was exchanged twice")
                    seen |= changed
                    count += 1
                if (first ^ b).bit_count()!=2*(t-1):
                    raise ValueError("wrong distance from start")
                before = b
        if next(rows, None) is not None:
            raise ValueError("unconsumed rows")
    print(f"Verified {count:,} single exchanges through Q14. No vertex was used twice within a chain.")

if __name__ == "__main__":
    check("gray.csv")
