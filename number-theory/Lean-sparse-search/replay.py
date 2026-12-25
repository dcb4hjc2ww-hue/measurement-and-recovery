"""Check the arithmetic and the search strategy. Add --project for formal replay."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from functools import lru_cache
import json
import os
import re
import subprocess
from math import isqrt
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
ENV = dict(os.environ)
for name in ('GIT_CONFIG_COUNT', 'GIT_CONFIG_PARAMETERS', 'PYTHONOPTIMIZE'):
    ENV.pop(name, None)


def require(truth, msg):
    if not truth:
        raise SystemExit(msg)


def run(*args, cwd=ROOT):
    p = subprocess.run(args, cwd=cwd, env=ENV, capture_output=True, text=True, timeout=420)
    if p.returncode:
        raise SystemExit(p.stdout + p.stderr + f'\nCommand failed with code {p.returncode}: {args[0]}')
    return p


def digest(f):
    return sha256(f.read_bytes()).hexdigest()


@lru_cache(None)
def best(n, failed, rounds):
    """Try every subset of useful cuts, then optimize each branch separately."""
    if n < 2:
        return 0
    if not rounds:
        return float('inf')
    # Number from 1. A cut after position i is possible iff i passes.
    # Duplicate or constant queries cost tests and give no information.
    m = min(n-1, n-failed)
    opt = float('inf')
    for mask in range(1 << m):
        ends = [i+1 for i in range(m) if (mask >> i) & 1] + [n]
        worst = start = 0
        for end in ends:
            worst = max(worst, best(end-start, failed if end == n else 0, rounds-1))
            start = end
        opt = min(opt, len(ends)-1 + worst)
    return opt


def capacity(rounds, budget):
    if not rounds:
        return 1
    a, t = divmod(budget, rounds)
    return (a+1)**(rounds-t) * (a+2)**t


def sigma(n):
    return sum(i + (n//i if i*i != n else 0)
               for i in range(1, isqrt(n)+1) if n % i == 0)


def cut(i):
    if not i:
        return 9
    q = 2**(i+1)-1
    while any(q % d == 0 for d in range(3, isqrt(q)+1, 2)):
        q += 2
    return q


def readings():
    """For W = {1}, K = 2. Final column is the identity, a reference only."""
    vs = [cut(i) for i in range(31)] + [1]
    totals = [sigma(v) for v in vs]
    for i, v in enumerate(vs):
        require(v % 2 == 1 and v > 0, 'Invalid multiplier')
        if 0 < i < 31:
            require(totals[i] == v + 1, 'Nonprime threshold')
    cases = []
    for j in range(32):
        vals = [((2**(j+1)-1)*s, 2**(j+1)*v) for s,v in zip(totals,vs)]
        bits = [x <= y for x,y in vals]
        require(bits == [j <= i for i in range(32)], 'Wrong cut')
        # Round one gives the block, without consulting j.
        first = [7, 15, 23]
        base = 8*sum(not bits[i] for i in first)
        second = list(range(base, base+7))
        require(base+sum(not bits[i] for i in second) == j, 'Two-round reconstruction')
        path = []
        lo, hi = 0, 31
        while lo < hi:
            i = (lo+hi)//2
            path.append(i)
            if bits[i]:
                hi = i
            else:
                lo = i+1
        require(lo == j and len(path) == 5, 'Binary reconstruction')
        cases.append((vals, first, second, path))
    return vs, cases


def ceiling_check():
    """No factorization identity or threshold formula in the measured readings."""
    histories = [0]*9
    minimum = [None]*8
    for M in range(1, 258):
        if M % 2:
            for i in range(9):
                value = M << i
                histories[i] = 2*histories[i] + (sigma(value) <= 2*value)
        for n in range(1,9):
            distinct = len(set(histories[:n+1])) == n+1
            if distinct and minimum[n-1] is None:
                minimum[n-1] = M
            predicted = M >= 9 and any(sigma(p) == p+1 for p in range(max(2,2**n-1), M+1))
            require(distinct == predicted, f'Wrong size condition at {(n,M)}')
    require(minimum == [9,9,9,17,31,67,127,257], 'Wrong minimum caps')
    print('PASS  2,056 comparisons using direct divisor sums. Minimum caps', minimum)


def sparse_check():
    """All subsets of exponents 0..8, including the empty set, for 0..257."""
    prime = [True]*258
    prime[:2] = [False, False]
    for p in range(2, isqrt(257)+1):
        if prime[p]:
            for k in range(p*p, 258, p):
                prime[k] = False
    inputs = []
    for mask in range(512):
        exps = [i for i in range(9) if mask & (1 << i)]
        expected = 0
        if len(exps) >= 2:
            a = exps[-2]
            floor = max(3, (1 << (a+1))-1)
            expected = next(p for p in range(floor, 258) if prime[p])
            if 0 in exps and 1 in exps:
                expected = max(expected, 9)
        inputs.append((exps, expected))
    moves = [(es, es[:-1]+[c]) for es, _ in inputs if len(es) >= 2
             for c in range(es[-1]+1, 9)]
    gains = comparisons = 0
    histories = [0]*9
    checked = 0
    for M in range(258):
        if M % 2:
            for j in range(9):
                x = M << j
                histories[j] = 2*histories[j] + (sigma(x) > 2*x)
        for exps, expected in inputs:
            distinct = len({histories[i] for i in exps}) == len(exps)
            require(distinct == (M >= expected), f'Failure at {exps}, cap {M}')
            checked += 1
        if M > 0:
            for old, new in moves:
                before = len({histories[i] for i in old}) == len(old)
                after = len({histories[i] for i in new}) == len(new)
                require(not before or after, f'Lost separation at {old}, {new}, {M}')
                gain = after and not before
                require(gain == (old == [0, 1] and 3 <= M < 9), f'Bad gain at {old}, {new}, {M}')
                gains += int(gain)
                comparisons += 1
    require(gains == 42, 'Expected seven replacements at each of six caps')
    print(f'PASS  {comparisons:,} changes of largest exponent and cap, {gains} gains')
    print(f'PASS  {checked:,} subset and cap combinations, including 0 and 1 input')



def finite():
    count = 0
    for n in range(13):
        for fail in range(n+1):
            for r in range(6):
                optimum = best(n,fail,r)
                for B in range(10):
                    require((optimum <= B) == (fail <= 1 and n <= capacity(r,B)),
                            f'Counterexample at {(n,fail,r,B)}')
                    count += 1
    print(f'PASS  {count} small budget comparisons by exhaustive cut search')
    # Larger check by a different recurrence, maximizing over first batch size.
    prev = [1]*32
    minima = []
    for _ in range(5):
        prev = [max((b+1)*prev[B-b] for b in range(B+1)) for B in range(32)]
        minima.append(next(B for B,n in enumerate(prev) if n >= 32))
    require(minima == [31,10,7,6,5], '32-input costs')
    ceiling_check()
    sparse_check()
    vs,cases = readings()
    require(max(vs) == 2147483647 and vs[:4] == [9,3,7,17], 'Wrong multipliers')
    require(len({tuple(x <= y for x,y in vals[:-2]) for vals,*_ in cases}) == 31,
            'Removing the last cut should leave 31 signatures')
    require(len({tuple(x <= y for x,y in vals) for vals,*_ in cases}) == 32, 'Duplicate rows')
    require([sigma(3*2**i) <= 6*2**i for i in range(4)] == [True,True,False,False],
            'Failure example')
    print('PASS  32-input costs', minima, 'and 1,024 exact readings, including 32 reference cells')
    print('PASS  one and two initial failures at W = {3}')



def formal(project, work, ref):
    def local(*args):
        return run(*args, cwd=project).stdout.strip()

    for file, fingerprint in ref['inputs'].items():
        target = ROOT/file if file.endswith('.lean') else project/file
        require(digest(target) == fingerprint, f'Different file: {file}')
    require(local('git','rev-parse','HEAD') == ref['fc_commit'], 'Different Formal Conjectures pin')
    for lib, rev in ref['dependencies'].items():
        path = project/'.lake/packages'/lib
        require(local('git','-C',path,'rev-parse','HEAD') == rev, f'Different {lib} pin')
        require(not local('git','-C',path,'status','--porcelain','--untracked-files=no'),
                f'Modified dependency: {lib}')
    ENV['ELAN_TOOLCHAIN'] = ref['toolchain']
    bindir = Path(local('elan','which','lean')).parent
    lean = bindir/'lean'
    require('version 4.33.1,' in local(lean,'--version'), 'Wrong Lean version')
    ENV.pop('LEAN_PATH',None)
    search = local(bindir/'lake','env','printenv','LEAN_PATH')
    ENV['LEAN_PATH'] = f'{work}{os.pathsep}{search}'
    names = set()
    modules = {'OddProbe':'OddProbe', 'DivisorProbe':'DivisorWindow'}
    require(list(modules)==ref['modules'], 'Unexpected module list or order')
    for mod, ns in modules.items():
        src = ROOT/(mod+'.lean')
        local(lean, '-j3', '-DwarningAsError=true', '-R', ROOT, '-o', work/(mod+'.olean'), src)
        print(f'PASS  fresh Lean compilation of {mod} with warnings as errors', flush=True)
        checked = run(bindir/'leanchecker', '-v', mod, cwd=project)
        require('replaying '+mod in checked.stdout+checked.stderr, 'Missing replay confirmation')
        print(f'PASS  kernel replay of {mod}', flush=True)
        names.update(ns+'.'+n for n in re.findall(r'^(?:lemma|theorem) (\w+)',src.read_text(),re.M))
    require(names == set(ref['theorem_axioms']) and len(names) == 47, 'Declaration list changed')
    audit = work/'Audit.lean'
    audit.write_text('import DivisorProbe\n' + ''.join(f'#print axioms {t}\n' for t in sorted(names))
        + '\nopen DivisorWindow Finset\n'
        + '#eval (List.range 5).map (fun i => searchable {1} (fun j => 2^j) (i+1) 3 (range 8))\n'
        + '#eval searchable {3} (fun j => 2^j) 2 2 (range 4)\n')
    log = local(lean, '-j3', '-DwarningAsError=true', '-R', work, audit)
    found = {t:[a.strip() for a in ax.split(',') if a.strip()]
             for t,ax in re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", log, re.M)}
    for t in re.findall(r"^'([^']+)' does not depend on any axioms", log, re.M):
        found[t] = []
    require(found == ref['theorem_axioms'], 'Axiom report changed')
    allowed = {'Quot.sound','propext','Classical.choice'}
    require(all(set(v) <= allowed for v in found.values()), 'Unexpected axiom')
    require(log.splitlines()[-2:] == ['[false, false, true, true, true]','false'], 'Wrong executable decision')
    print(f'PASS  {len(found)} named results and 6 executable decisions')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--project', type=Path, help='Pinned Formal Conjectures checkout with built dependencies')
    args = parser.parse_args()
    hashes = (ROOT/'SHA256SUMS').read_text().splitlines()
    expected = {'DivisorProbe.lean','OddProbe.lean','README.md','replay.py','verification.json'}
    require(len(hashes)==5 and {h.split('  ',1)[1] for h in hashes}==expected, 'Bad manifest')
    for line in hashes:
        fingerprint, name = line.split('  ', 1)
        require(digest(ROOT/name) == fingerprint, f'Checksum mismatch: {name}')
    print('PASS  recorded file checksums', flush=True)
    finite()
    if args.project:
        with TemporaryDirectory(prefix='divisor-probe-') as d:
            formal(args.project.resolve(), Path(d), json.loads((ROOT/'verification.json').read_text()))
    else:
        print('Lean replay omitted. Use --project for the formal checks.')


if __name__ == '__main__':
    main()
