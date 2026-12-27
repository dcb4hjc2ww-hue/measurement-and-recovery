"""Compare least-direction splits in orbit files. Each main row is a Q7 orbit."""
from collections import Counter
from measures import read
import sys
def split(a):
    both=[]
    for d in map(lambda j:1<<j,range(7)):
        w=tuple(sorted(sum((a[x]&~d).bit_count() for x in range(128) if x&d==s)//2 for s in (0,d)))
        both.append((304-sum(w),w[1]))
    t=min(both)[0]
    return t,tuple(sorted(u for t1,u in both if t==t1))
def inventory(src):
    return Counter(split(a) for a in read(src))
if __name__=="__main__":
    for src in sys.argv[1:]:
        C=inventory(src)
        print(src, sum(C.values()))
        for t in range(40,44):
            print(t, sum(r for (m,x),r in C.items() if m==t), {u:sum(r for (m,x),r in C.items() if m==t and u in x) for u in [131,132]})
        print(sorted((x,r) for (m,x),r in C.items() if m==43))
