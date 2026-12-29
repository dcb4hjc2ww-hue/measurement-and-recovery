"""Generate the blue mask at a requested time. Python 3.10 or later.
Vertex 4*g(i)+2*layer+slot has mask bit of that index, low bit first.
Run 'python3 interval.py 6 16' or 'python3 interval.py --all 14 > gray.csv'.
"""
import sys

def gray(i):
    return i^(i>>1)

def slot(i):
    assert i>0
    return (i//(i&-i))//2%2

def start(d,T):
    if d<2 or not 1<=T<=2**(d-2):
        raise ValueError("Require d >= 2 and 1 <= T <= 2^(d-2)")
    # Begin with a complete facet and exchange exactly T-1 disjoint pairs.
    b=bytearray([0x33]*((1<<d)+7>>3))
    if d==2:b[0]=3
    for i in range(1,T):
        a=4*gray(i)+slot(i)
        z=4*gray(i-1)+2+slot(i)
        b[a//8]^=1<<(a%8)
        b[z//8]^=1<<(z%8)
    return int.from_bytes(b,'little')

if __name__=='__main__':
    if sys.argv[1]=='--all':
        print('d,rounds,blue_hex')
        for d in range(2,int(sys.argv[2])+1):
            for t in range(1,2**(d-2)+1):
                print(f'{d},{t},{start(d,t):x}')
    else:
        print(format(start(int(sys.argv[1]),int(sys.argv[2])),'x'))
