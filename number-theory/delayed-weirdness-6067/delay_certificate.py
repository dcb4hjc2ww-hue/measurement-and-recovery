"""A direct integer checker for exact first failures at prescribed finite heights.
The unbounded theorem separately uses repunits of prime length, without assuming primes of this form."""
from pathlib import Path
from math import gcd,isqrt
import sys,json
D=Path(__file__).resolve().parent
b=4030;r=6067
def sums(d):
    a={0:()}
    for x in d:
        for j,t in list(a.items()):a[j+x]=t+(x,)
    return a
d=[x for x in range(1,b+1) if b%x==0]
A=sums(d[:-1]);F=sums(d);S=sum(d)
assert __debug__ and S>2*b and b not in A and b-1 in A
assert r-1 in F and all(x%r for x in F if x)
assert gcd(b,r)==1 and all(r%i for i in range(2,isqrt(r)+1))
def check(k,t):
    P=t*r**k+1
    assert k>=1 and t in F and t>=2 and gcd(P,b*r)==1
    # Elementary one-factor Pocklington. Every prime divisor has order divisible by r^k.
    assert r**(2*k)>P
    assert pow(2,P-1,P)==1 and gcd(pow(2,(P-1)//r,P)-1,P)==1
    assert S*((r**k-1)//(r-1))<P
    # A representation at exactly k, even when the entries themselves are large.
    parts=[P*x*r**k for x in A[b-1]]
    parts.extend(P*x*r**i for i in range(k) for x in F[r-1])
    parts.extend(x*r**k for x in F[t]);parts.append(1)
    N=P*b*r**k
    assert len(set(parts))==len(parts) and all(0<u<N and N%u==0 for u in parts) and sum(parts)==N
    return dict(first_failure=k,coefficient=t,prime_test_base=2,prime=str(P),base=str(P*b),
                witness_length=len(parts),top_digit_subset=F[t],strict_lower_margin=str(P-S*((r**k-1)//(r-1))))
if __name__=='__main__':
    if not __debug__ or len(sys.argv)!=1:
        raise SystemExit('Run python3 -B delay_certificate.py without optimization or arguments')
    o=json.loads((D/'finite-delays.json').read_text())
    for t in o:
        v=check(t['first_failure'],t['coefficient'])
        assert json.loads(json.dumps(v))==json.loads(json.dumps(t))
        print(t['first_failure'],t['coefficient'],len(t['prime']),t['witness_length'],flush=True)
